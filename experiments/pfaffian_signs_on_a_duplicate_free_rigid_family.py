"""Six-matching Pfaffian certificate and a connected gluing of native NAE blocks."""
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import xor

from reading_native_signs_from_matching_counts_modulo_three import graph


ROWS = list(combinations(range(5), 3))[:-1]
OMISSIONS = ("000000121", "000012111", "000012200",
             "000021100", "001100220", "001121110")
SCAFFOLD = list(combinations(range(4), 2))


def edges_of(adjacency):
    return [(i, j) for i, neighbors in enumerate(adjacency) for j in sorted(neighbors) if i < j]


def incidence_masks(edges):
    masks = [0] * (1 + max(b for a, b in edges))
    for i, (a, b) in enumerate(edges):
        masks[a] |= 1 << i
        masks[b] |= 1 << i
    return masks


def crossing_masks(edges):
    return [sum(1 << i for i, (c, d) in enumerate(edges) if a < c < b < d)
            for a, b in edges]


def exponent(word, crossing):
    total = 0
    selected = word
    while selected:
        bit = selected & -selected
        total ^= (word & crossing[bit.bit_length() - 1]).bit_count() & 1
        selected ^= bit
    return total


def fill_omissions(adjacency, named, digits, edges):
    index = {e: i for i, e in enumerate(edges)}
    used = set()
    selected = 0
    for row, digit in enumerate(digits):
        port = named[row, int(digit)]
        used.update((row, port))
        selected |= 1 << index[row, port]

    def fill(remaining):
        if not remaining:
            yield 0
            return
        a = min(remaining, key=lambda v: len(adjacency[v] & remaining))
        for b in adjacency[a] & remaining:
            bit = 1 << index[tuple(sorted((a, b)))]
            for rest in fill(remaining - {a, b}):
                yield bit | rest

    (completion,) = fill(set(range(len(adjacency))) - used)
    return selected | completion


def check_three_edge_connected(edges):
    """After deleting any single edge, find bridges by DFS low-link values."""
    incidence = incidence_masks(edges)
    adjacent = [[] for _ in incidence]
    for index, (a, b) in enumerate(edges):
        adjacent[a].append((b, index))
        adjacent[b].append((a, index))
    for removed in range(len(edges)):
        seen = {}

        def visit(v, parent_edge):
            seen[v] = len(seen)
            low = seen[v]
            for w, index in adjacent[v]:
                if index in (parent_edge, removed):
                    continue
                if w in seen:
                    low = min(low, seen[w])
                else:
                    child = visit(w, index)
                    assert child <= seen[v], (removed, index)
                    low = min(low, child)
            return low

        visit(0, -1)
        assert len(seen) == len(incidence)


def local_data():
    adjacency, named = graph(ROWS)
    edges = edges_of(adjacency)
    masks = incidence_masks(edges)
    selected = [fill_omissions(adjacency, named, digits, edges) for digits in OMISSIONS]
    assert (len(masks), len(edges)) == (60, 90)
    assert all((m & w).bit_count() == 1 for m in masks for w in selected)
    assert reduce(xor, selected) == 0
    assert [exponent(w, crossing_masks(edges)) for w in selected] == [1, 1, 0, 1, 0, 0]
    check_three_edge_connected(edges)
    taps = [(r, named[r, 2]) for r in range(3)]
    return edges, selected, taps


def glued_graph(old_edges, selected, taps):
    """Identify the assigned majority sites by joining their trivalent trees."""
    local_edges = []
    replacements = {}
    for e in old_edges:
        if e not in taps:
            replacements[e] = ([len(local_edges)], [])
            local_edges.append(e)
            continue
        a, b = e
        left = 60 + 3 * taps.index(e)
        right, port = left + 1, left + 2
        i = len(local_edges)
        local_edges.extend([(a, left), (b, right), (left, right), (left, port), (right, port)])
        replacements[e] = ([i, i + 1], [i + 2])
    local = []
    for w in selected:
        indices = (j for i, e in enumerate(old_edges)
                   for j in replacements[e][0 if w >> i & 1 else 1])
        local.append(sum(1 << j for j in indices))
    stride = len(local_edges)
    edges = [(a + 69 * v, b + 69 * v) for v in range(4) for a, b in local_edges]
    slots = Counter()
    named_sites = {}
    fixed = 0
    for link, (v, w) in enumerate(SCAFFOLD):
        endpoints = []
        for vertex in (v, w):
            slot = slots[vertex]
            endpoints.append(69 * vertex + 62 + 3 * slot)
            named_sites[vertex, 2 + slot] = link
            slots[vertex] += 1
        fixed |= 1 << len(edges)
        edges.append(tuple(endpoints))
    for v in range(4):
        for i in range(2):
            named_sites[v, i] = len(SCAFFOLD) + 2 * v + i
    native = [tuple(named_sites[v, i] for i in row) for v in range(4) for row in ROWS]
    assert len(set(tuple(sorted(r)) for r in native)) == 36
    return edges, [[w << (v * stride) for w in local] for v in range(4)], fixed, native


def boundary_counts():
    degree = Counter(i for row in ROWS for i in row)
    target = sum(1 << i for i, d in degree.items() if d & 1)
    counts = Counter({0: 1})
    for row in ROWS:
        new = Counter()
        for value, n in counts.items():
            for i in row:
                new[value ^ (1 << i)] += n
        counts = new
    table = [counts[target ^ (s << 2)] for s in range(8)]
    assert table[0] == 1220
    assert [v % 3 for v in table] == [0 if s.bit_count() & 1 else 2 for s in range(8)]
    total = 0
    for word in range(1 << len(SCAFFOLD)):
        sector = 1
        for v in range(4):
            ports = [j for j, e in enumerate(SCAFFOLD) if v in e]
            mask = sum(((word >> j) & 1) << i for i, j in enumerate(ports))
            sector *= table[mask]
        total += sector
    assert total % 3 == (1220 ** 4 * 2 ** 3) % 3
    return total


def main():
    old, selected, taps = local_data()
    edges, choices, fixed, rows = glued_graph(old, selected, taps)
    check_three_edge_connected(edges)
    vertex_masks = incidence_masks(edges)
    crossing = crossing_masks(edges)
    def full(indices):
        return reduce(xor, (v[i] for v, i in zip(choices, indices)), fixed)
    origin = exponent(full([0] * 4), crossing)
    signs = []
    for v in range(4):
        values = []
        for i in range(6):
            indices = [0] * 4
            indices[v] = i
            values.append(origin ^ exponent(full(indices), crossing))
        assert sum(values) % 2 == 1
        signs.append(values)
    for indices in product(range(6), repeat=4):
        w = full(indices)
        assert all((m & w).bit_count() == 1 for m in vertex_masks)
        assert exponent(w, crossing) == reduce(xor, (s[i] for s, i in zip(signs, indices)), origin)
    sites = max(max(r) for r in rows) + 1
    row_masks = [sum(1 << i for i in row) for row in rows]
    words = [w for w in range(1 << sites) if all(w & m not in (0, m) for m in row_masks)]
    assert len(words) == 2 and words[0] ^ words[1] == (1 << sites) - 1
    functionals = [f for f in product(range(3), repeat=6) if sum(f) % 3 == 1]
    for profile in product(range(3), repeat=6):
        sign_profile = 0 not in profile and profile.count(2) % 2
        if sign_profile:
            killed = sum((sum(profile) - 2 * (a + b)) % 3 == 0
                         for a, b in combinations(profile, 2))
            assert killed >= 9
        if sign_profile or 0 in profile:
            killed = sum(sum(a * b for a, b in zip(f, profile)) % 3 == 0
                         for f in functionals)
            assert killed == (len(functionals) if not any(profile) else len(functionals) // 3)
    count = boundary_counts()
    print(f"Six exact local matchings; 1,296 product matchings with signs on {len(vertex_masks)} vertices.")
    print(f"Three-edge connectivity verified on both graphs; two native words on {sites} sites.")
    print(f"Eight local boundaries; 64 global sectors give {count} matchings, residue {count % 3}.")


if __name__ == "__main__":
    main()
