"""Two-port parity projection, matching obstruction, and terminal moments."""

from itertools import combinations
from random import Random

from prime_cancellation import canonical_cut_rank, graph_rows, prime
from terminal_signature_actions import BORDERS, parity, pfaffian, signatures

BASE = graph_rows(6, [(0, 1), (0, 5), (1, 2), (1, 3), (2, 3),
                      (2, 4), (2, 5), (3, 4), (4, 5)])
MATCH = graph_rows(6, [(0, 2), (1, 3), (4, 5)])
LABELS = (5, 4, 5, 2, 2, 2)


def image(columns, word):
    result = 0
    for i, column in enumerate(columns):
        if word >> i & 1:
            result ^= column
    return result


def violation(rows, word):
    return word & image(rows, word)


def check_base():
    fiber = [y for y in range(64) if image(LABELS, y) == 1]
    assert {violation(BASE, y) for y in fiber} == {3, 6, 12, 17, 18, 36, 40}
    assert all(violation(BASE, y) != violation(MATCH, z) for y in fiber for z in range(64))
    for shore in range(1, 63):
        assert canonical_cut_rank(BASE, shore) + canonical_cut_rank(MATCH, shore) >= 2


def host(ordinary, marker, blocks, marks):
    offsets = [0]
    for block in blocks:
        offsets.append(offsets[-1] + len(block))
    rows = []
    for i, block in enumerate(blocks):
        for k, local in enumerate(block):
            row = local << offsets[i]
            for j, other in enumerate(blocks):
                if ordinary[i] >> j & 1:
                    row ^= ((1 << len(other)) - 1) << offsets[j]
                if (marks[i] >> k & 1) and (marker[i] >> j & 1):
                    row ^= marks[j] << offsets[j]
            rows.append(row)
    return rows, offsets


def check_projection():
    rng = Random(1104)
    words = 0
    for _ in range(32):
        b = 3
        edges = list(combinations(range(b), 2))
        ordinary, marker = [graph_rows(b, [e for e in edges if rng.randrange(2)]) for _ in range(2)]
        # Type zero comprises the first two vertices, with opposite adjacencies to type one.
        blocks = [graph_rows(3, [(0, 2)] + ([(0, 1)] if rng.randrange(2) else [])) for _ in range(b)]
        marks = [4] * b
        rows, offsets = host(ordinary, marker, blocks, marks)
        seen = set()
        for x in range(1 << offsets[-1]):
            parts = [(x >> offset) & 7 for offset in offsets[:-1]]
            y = sum(parity(w) << i for i, w in enumerate(parts))
            z = sum(parity(w & marks[i]) << i for i, w in enumerate(parts))
            if not violation(rows, x):
                seen.add((y, z))
            words += 1
        assert seen == {(y, z) for y in range(8) for z in range(8)
                        if violation(ordinary, y) == violation(marker, z)}
    return words


def check_subdivisions():
    tested = 0
    for n in range(3, 7):
        cycle = [(i, (i + 1) % n) for i in range(n)]
        variants = [cycle]
        if n >= 4:
            variants.append(cycle + [(0, 2)])
        for edges in variants:
            inc = [(u, n + j) for j, edge in enumerate(edges) for u in edge]
            rows = graph_rows(n + len(edges), inc)
            full = (1 << len(rows)) - 1
            assert prime([full ^ (1 << i) ^ row for i, row in enumerate(rows)])
            tested += 1
    return tested


def check_signatures():
    # Include the marker vertices in the matrix; force them absent in every subset.
    # Two unmarked copies per group are enough to check every support on 12 clone bits.
    block = graph_rows(3, [(0, 1), (0, 2)])
    rows, offsets = host(BASE, MATCH, [block] * 6, [4] * 6)
    labels = [label for label in LABELS for _ in range(3)]
    source = signatures([[row >> j & 1 for j in range(6)] for row in BASE], LABELS)
    n = len(rows)
    matrix = [[row >> j & 1 for j in range(n)] + [label >> j & 1 for j in range(3)]
              for row, label in zip(rows, labels)]
    matrix += [[label >> j & 1 for label in labels] + [0] * 3 for j in range(3)]
    pf = pfaffian(matrix)
    for x in range(1 << 12):
        parts = [(x >> (2*i)) & 3 for i in range(6)]
        support = sum(part << offsets[i] for i, part in enumerate(parts))
        y = sum(parity(part) << i for i, part in enumerate(parts))
        vector = tuple(pf(support | u << n) for u in BORDERS[parity(support)])
        assert vector == source[y]
    return 1 << 12


if __name__ == "__main__":
    check_base()
    print(check_projection(), "two-port words;", check_subdivisions(), "prime subdivision complements;",
          check_signatures(), "principal terminal signatures")
