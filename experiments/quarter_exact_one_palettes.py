"""Finite controls for rounding quarter marginals on native exact-one triples."""

from itertools import combinations, product


def valid(rows, active):
    return all(sum(i in active for i in row) == 1 for row in rows)


def edge_source(n, edges):
    h = n
    rows = [(u, v, h + j) for j, (u, v) in enumerate(edges)]
    other, zero, s, t = range(n + len(edges), n + len(edges) + 4)
    rows.extend([(h, other, zero), (other, s, t)])
    counts = [1] * n + [2] * len(edges) + [2, 0, 1, 1]
    return rows, counts


def lift(rows, counts):
    copies = [[(i, j) for j in range(k)] for i, k in enumerate(counts)]
    edges = set()
    for row in rows:
        vertices = [vertex for i in row for vertex in copies[i]]
        assert len(vertices) == 4
        edges.update(tuple(sorted(edge)) for edge in combinations(vertices, 2))
    return edges


def edge_palettes(colors, edges):
    all_colors = set(range(4))
    old = [{c} for c in colors]
    halves = [all_colors - {colors[u], colors[v]} for u, v in edges]
    assert all(len(pair) == 2 for pair in halves)
    other = all_colors - halves[0]
    for a, b in (sorted(halves[0]), sorted(halves[0], reverse=True)):
        yield old + halves + [other, set(), {a}, {b}]


def decode(rows, counts, lifted, palettes):
    assert [len(p) for p in palettes] == counts
    assignment = {(i, j): c for i, p in enumerate(palettes)
                  for j, c in enumerate(sorted(p))}
    assert all(assignment[a] != assignment[b] for a, b in lifted)
    words = tuple(frozenset(i for i, p in enumerate(palettes) if c in p)
                  for c in range(4))
    assert all(valid(rows, word) for word in words)
    assert [sum(i in word for word in words) for i in range(len(counts))] == counts
    return words


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def five_cycle():
    n = 5
    edges = cycle(n)
    rows, counts = edge_source(n, edges)
    lifted = lift(rows, counts)
    hole = {tuple(sorted(((u, 0), (v, 0)))) for u, v in edges}
    assert {e for e in lifted if all(i < n for i, j in e)} == hole
    actual_words = set()
    for bits in product((0, 1), repeat=len(counts)):
        word = frozenset(i for i, bit in enumerate(bits) if bit)
        if valid(rows, word) and n + len(edges) + 1 not in word:
            actual_words.add(word)
    decompositions = set()
    for colors in product(range(4), repeat=n):
        if any(colors[u] == colors[v] for u, v in edges):
            continue
        for palettes in edge_palettes(colors, edges):
            words = decode(rows, counts, lifted, palettes)
            assert set(words) <= actual_words
            assert sum(n in w for w in words) == 2
            decompositions.add(words)
    # Independent inverse check: enumerate triples of pinned native words,
    # force the fourth by remaining occurrence counts.
    inverse = set()
    for first in product(actual_words, repeat=3):
        missing = [k - sum(i in w for w in first) for i, k in enumerate(counts)]
        if all(k in (0, 1) for k in missing):
            last = frozenset(i for i, k in enumerate(missing) if k)
            if last in actual_words:
                inverse.add(first + (last,))
    assert decompositions == inverse and len(inverse) == 480
    return len(actual_words), len(inverse)


def odd_wheels():
    checked = 0
    for n in (3, 4, 5, 6, 7):
        edges = cycle(n)
        rows = [(u, v, n) for u, v in edges]
        counts = [2] * n + [0]
        assert valid(rows, {n})
        assert all(sum(counts[i] for i in row) == 4 for row in rows)
        words = [bits for bits in product((0, 1), repeat=n)
                 if valid(rows, {i for i, bit in enumerate(bits) if bit})]
        assert len(words) == (2 if n % 2 == 0 else 0)
        # The next 2-subset is forced to be the complement of its neighbor.
        surviving = 0
        for initial in combinations(range(4), 2):
            palettes = [set(initial)]
            for _ in range(n - 1):
                palettes.append(set(range(4)) - palettes[-1])
            if palettes[-1].isdisjoint(palettes[0]):
                decode(rows, counts, lift(rows, counts), palettes + [set()])
                surviving += 1
        assert surviving == (6 if n % 2 == 0 else 0)
        checked += 1
    return checked


def grid(length):
    edges = []
    for y, x in product(range(length), repeat=2):
        v = y * length + x
        if x + 1 < length:
            edges.append((v, v + 1))
        if y + 1 < length:
            edges.append((v, v + length))
    n = length**2
    colors = [(y % 2) * 2 + x % 2 for y, x in product(range(length), repeat=2)]
    rows, counts = edge_source(n, edges)
    lifted = lift(rows, counts)
    for palettes in edge_palettes(colors, edges):
        decode(rows, counts, lifted, palettes)
    return len(rows), sum(counts), len(lifted)


if __name__ == "__main__":
    words, lists = five_cycle()
    print(f"Five-cycle: {words} exact words with z=0; all {lists} ordered decompositions recovered")
    print(f"Common-mark wheels: {odd_wheels()} sizes checked, including both parities")
    rows, sites, edges = grid(12)
    print(f"12 by 12 grid: {rows} native rows, {sites} clone vertices, {edges} edges")
