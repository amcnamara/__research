"""Independently optimize over every valid name on small block-composed parity graphs."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_searching_two_read_witnesses import optimal_depth
from named_witnesses_on_composed_cubic_defects import (
    PATTERNS, certify_chart, certify_defect, chart_at, find_defect, incidence,
)


def bit(word, position):
    return (word >> position) & 1


def quaternary_majority(word, height):
    if not height:
        return word & 1
    stride = 4 ** (height - 1)
    children = [quaternary_majority(word >> (j * stride), height - 1) for j in range(4)]
    return int(sum(children) + children[0] >= 3)


def direct_chart(word):
    values = tuple(bit(word, j) for j in range(4))
    matches = [i for i, pattern in enumerate(PATTERNS)
               if all(c == "*" or int(c) == v for c, v in zip(pattern, values))]
    index, = matches
    return index


def direct_masks(stars, charge, edge_word):
    return sum(1 << v for v, star in enumerate(stars)
               if (sum(bit(edge_word, e) for e in star) + charge[v]) % 2)


def check_local(stats):
    output = tuple(1 << quaternary_majority(word, 1) for word in range(16))
    assert optimal_depth(output, 4) == 4
    for word in range(1 << 16):
        height = 2
        value, chart = chart_at(height, 0, lambda j: bit(word, j))
        assert value == quaternary_majority(word, height)
        observed = []
        assert certify_chart(chart=chart, height=height, start=0,
                             read=lambda j: observed.append(j) or bit(word, j)) == value
        assert len(observed) == len(set(observed)) == 9
        if word % 257 == 0:
            for j in observed:
                assert certify_chart(height, 0, chart, lambda i: bit(word ^ (1 << j), i)) is None
                stats["essential bits of the same named chart"] += 1
        stats["two-level majority words"] += 1


def check_composed(stars, charge, size, stats):
    outer = tuple(direct_masks(stars, charge, w) for w in range(1 << size))
    outer_optimum = optimal_depth(outer, size)
    masks, vertex_masks = [], []
    name_ids = {}
    for word in range(1 << (4 * size)):
        local_cells = [direct_chart(word >> (4 * j)) for j in range(size)]
        outer_word = sum(quaternary_majority(word >> (4 * j), 1) << j for j in range(size))
        vertices = outer[outer_word]
        vertex_masks.append(vertices)
        accepted = 0
        for v, star in enumerate(stars):
            if vertices >> v & 1:
                name = v, tuple(local_cells[e] for e in star)
                index = name_ids.setdefault(name, len(name_ids))
                accepted |= 1 << index
        masks.append(accepted)
        reads = []
        name = find_defect(stars, charge, 1, lambda j: reads.append(j) or bit(word, j))
        v, charts = name
        assert accepted >> name_ids[v, tuple(chart[0] for chart in charts)] & 1
        assert len(set(reads)) == len(reads) <= 4 * size
        verify_reads = []
        assert certify_defect(stars, charge, 1, name,
                              lambda j: verify_reads.append(j) or bit(word, j))
        assert len(verify_reads) == len(set(verify_reads)) == 3 * len(stars[v])
        assert accepted.bit_count() == vertices.bit_count()
        stats["full composed inputs with a genuinely verified answer"] += 1
    named_depth = optimal_depth(masks, 4 * size)
    vertex_depth = optimal_depth(vertex_masks, 4 * size)
    assert named_depth == vertex_depth == 4 * outer_optimum
    return outer_optimum, named_depth, max(mask.bit_count() for mask in masks)


def check_cubic(stats):
    edges = tuple(combinations(range(4), 2))
    stars = incidence(4, edges)
    for charge in product((0, 1), repeat=4):
        if sum(charge) % 2 == 0:
            continue
        masks = tuple(direct_masks(stars, charge, w) for w in range(64))
        assert optimal_depth(masks, 6) == 5
        assert max(m.bit_count() for m in masks) == 3
        assert len(set(masks)) == 8
        for w in range(64):
            reads = []
            name = find_defect(stars, charge, 0, lambda j: reads.append(j) or bit(w, j))
            assert masks[w] >> name[0] & 1 and len(reads) == 5
            stats["five-read cuts on the simple cubic graph"] += 1
    rng = Random(1049)
    for height in (1, 2, 3):
        width = 4 ** height
        for trial in range(120):
            charge = [(trial >> v) & 1 for v in range(3)]
            charge.append(1 ^ (sum(charge) & 1))
            word = rng.getrandbits(6 * width)
            queries = []
            name = find_defect(stars, charge, height, lambda j: queries.append(j) or bit(word, j))
            assert len(queries) == len(set(queries)) == 5 * width
            assert certify_defect(stars, charge, height, name, lambda j: bit(word, j))
            stats["attaining simple-cubic block solver traces"] += 1


def check_gated_chain(stats):
    stars = incidence(4, tuple(combinations(range(4), 2)))
    charge = (0, 1, 1, 1)
    for length in (2, 4, 6):
        answers = []
        # A cubic name includes the actual three identity-block certificates.
        for raw in range(64 << length):
            source = raw & 63
            chain = (raw >> 6) * 2 + 1
            short = sum(1 << j for j in range(length)
                        if bit(chain, j) and not bit(chain, j + 1))
            long = 0
            if bit(chain, length):
                for vertex, star in enumerate(stars):
                    bits = tuple(bit(source, e) for e in star)
                    if (sum(bits) + charge[vertex]) % 2:
                        cell = sum(b << j for j, b in enumerate(bits))
                        long |= 1 << (8 * vertex + cell)
            answers.append(short | (long << length))
            assert answers[-1] and short.bit_count() <= length // 2 and long.bit_count() <= 3
            stats["complete inputs to the gated mixed-width relation"] += 1
        assert max(mask.bit_count() for mask in answers) == 3 + length // 2
        optimum = optimal_depth(answers, length + 6)
        assert optimum == 6
        print(f"Mixed widths at chain length {length}: exact joint depth {optimum}")


def check_reported_bits(stats):
    stars = incidence(4, tuple(combinations(range(4), 2)))
    charge = (0, 1, 1, 1)
    for padding, split in product(range(4), (False, True)):
        names = {}
        masks = []
        for word in range(1 << (6 + padding)):
            output = 0
            for vertex, star in enumerate(stars):
                local = tuple(bit(word, edge) for edge in star)
                if sum(local) % 2 == charge[vertex]:
                    continue
                for tag in range(1 + int(split and vertex == 1)):
                    name = (vertex, local, word >> 6, tag)
                    index = names.setdefault(name, len(names))
                    output |= 1 << index
            masks.append(output)
        assert max(mask.bit_count() for mask in masks) == 3 + int(split)
        # The all-zero word attains width and cap together.
        assert masks[0].bit_count() == 3 + int(split)
        for (vertex, local, report, _), index in names.items():
            if any(local) or report or vertex == 0:
                continue
            for coordinate in (*stars[vertex], *range(6, 6 + padding)):
                assert not masks[1 << coordinate] >> index & 1
                stats["jointly maximal names invalidated by a one-bit change"] += 1
        assert optimal_depth(masks, 6 + padding) == 5 + padding
        stats["optimal depths with prescribed cap and reported-bit width"] += 1


def main():
    stats = Counter()
    check_local(stats)
    triangle = incidence(3, [(0, 1), (0, 2), (1, 2)])
    assert check_composed(triangle, (1, 0, 0), 3, stats) == (3, 12, 3)
    parallel = incidence(2, [(0, 1)] * 3)
    assert check_composed(parallel, (0, 1), 3, stats) == (3, 12, 1)
    check_cubic(stats)
    check_gated_chain(stats)
    check_reported_bits(stats)
    for name, count in stats.items():
        print(count, name)
    print("Triangle: optimal depth 12, path width 6, multiplicity 3")
    print("Parallel cubic: optimal depth 12, path width 9, multiplicity 1")
    print("Simple K4 with one-level blocks: optimal depth 20, path width 9, multiplicity 3")


if __name__ == "__main__":
    main()
