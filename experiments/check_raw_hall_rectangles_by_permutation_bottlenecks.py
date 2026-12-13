"""Full nine-name output and local levels before the Hall residual problem.

No imports from the deletion-game, companion, or level search checkers.
The product residual feasibility question is outside this audit.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

F = (1 << 16)-1
CELLS = tuple(1 << i for i in range(16))
SHORE = range(4)


def bits(mask):
    return [e for e in CELLS if mask & e]


def rectangle(rows, cols):
    return sum(1 << (4*i+j) for i in rows for j in cols)


LINES = tuple(rectangle([i], SHORE) for i in SHORE) + tuple(
    rectangle(SHORE, [i]) for i in SHORE)
D = tuple(F ^ e ^ f for line in LINES for e, f in combinations(bits(line), 2))
TRIPLES = tuple(line ^ e for line in LINES for e in bits(line))
WORDS = tuple(rectangle(a, b) for n in SHORE for a in combinations(SHORE, n+1)
              for b in combinations(SHORE, 4-n))


def levels():
    # A permutation may use a hole for free. A permutation with no live
    # entry certifies a negative host. Otherwise maximize the cheapest
    # single deletion on a permutation, plus one.
    transversals = [tuple(1 << (4*i+j) for i, j in enumerate(p)) for p in permutations(SHORE)]
    values = bytearray(F+1)
    for x in range(F+1):
        cost = max(min((values[x ^ e] for e in p if e & x), default=99)
                   for p in transversals)
        if cost != 99:
            values[x] = cost+1
        assert all(values[x ^ e] <= values[x] for e in bits(x))
    assert values[F] == 8 and all(values[F ^ e] == 7 for e in CELLS)
    assert all(values[i] == 6 for i in D)
    assert all(values[F ^ t] == 6 for t in TRIPLES)
    # One edge is compulsory on all equal-level descendants iff losing
    # that edge alone decreases the value.
    cores = {d: sum(e for e in bits(d) if values[d ^ e] < 6) for d in D}
    assert len(set(cores.values())) == 48
    assert all(w.bit_count() == 6 and w in WORDS for w in cores.values())
    for d, w in cores.items():
        a, b = bits(F ^ d)
        # Compulsory rectangle avoids both columns of a missing row
        # pair and that row itself. Transpose for column pairs.
        assert w == sum(e for e in CELLS
                        if not any(e & line and (a | b) & line for line in LINES))
    graph = {i: {j for j in D if i != j and values[i & j] == 6} for i in D}
    print("permutation levels", sorted(Counter(values).items()))
    return graph


def square(x, y):
    holes = F ^ (x & y)
    return holes.bit_count() == 4


def strong(x, y):
    return F ^ (x & y) in TRIPLES


def allowed(graph, low, *, ignore_squares=False):
    # A necessary coloring of a graph of level-capped doubles. Neighbors
    # must have different row types. A strong link forces identical types.
    color = {}
    for start in low:
        if start in color:
            continue
        color[start] = 0
        queue = [start]
        for i in queue:
            for j in graph[i].intersection(low):
                if ignore_squares and square(i, j):
                    continue
                if strong(i, j) or color.get(j) == color[i]:
                    return False
                if j not in color:
                    color[j] = 1-color[i]
                    queue.append(j)
    return True


def partitions(n, labels=()):
    if len(labels) == n:
        yield labels
        return
    for a in range(2+max(labels, default=-1)):
        yield from partitions(n, (*labels, a))


def triggered(mask, word):
    assert not word & mask
    return {F ^ e ^ f for e in bits(mask) for f in bits(word) if F ^ e ^ f in D}


def classify(graph):
    shape = Counter()
    for a in D:
        for b in graph[a]:
            if a < b:
                shape["strong" if strong(a, b) else "square" if square(a, b) else "L"] += 1
    assert shape == {"strong": 96, "square": 72, "L": 144}
    # Any two varying rows share a mismatching pair of columns.
    patterns = [{(i, j) for i, j in combinations(range(3), 2) if p[i] != p[j]}
                for p in partitions(3) if max(p)]
    assert all(len(p) >= 2 for p in patterns)
    assert all(p & q for p, q in product(patterns, repeat=2))
    # For constant B, unavailability after deleting a required edge
    # produces a linked pair of forced corners in both rows.
    tests = failures = 0
    for t, word in product(TRIPLES, WORDS):
        if not t & word:
            hits = triggered(t, word)
            assert any(graph[x].intersection(hits) for x in hits)
            assert not allowed(graph, hits)
            tests += 1
            failures += allowed(graph, hits, ignore_squares=True)
    assert tests == 704
    print("links, common local replies, replies surviving square ablation", dict(shape), tests, failures)

    # Sixteen is sharp for this coloring condition alone. Each line can
    # have two disjoint low doubles. Construct a coloring with two of each.
    mask = int("0011110001011010", 2)
    possible = {F ^ e for line in LINES for e in (line & mask, line & ~mask)}
    assert len(possible) == 16 and possible <= set(D) and allowed(graph, possible)

    patterns = Counter()
    constants = 0
    for w in WORDS:
        cells = bits(w)
        for p in partitions(len(cells)):
            by_cell = dict(zip(cells, p))
            low = {F ^ e ^ f for e, f in combinations(cells, 2)
                   if by_cell[e] != by_cell[f] and F ^ e ^ f in D}
            without = allowed(graph, low, ignore_squares=True)
            ok = allowed(graph, low)
            assert ok == (not max(p))
            patterns[len(cells), without, ok] += 1
            if without and not ok:
                assert len(cells) == 6 and len(low) == 3
                assert all(y in graph[x] and square(x, y) for x, y in combinations(low, 2))
        for local in WORDS:
            if not w & local:
                constants += 1
                assert not allowed(graph, triggered(w, local))
    assert patterns[4, True, False] == 0 and patterns[6, True, False] == 48
    print("top size, square ablated, full, census", sorted(patterns.items()), "local", constants)


def raw_menu():
    menus = {}
    for s in range(1 << 16):
        if s.bit_count() != 9 or (s & 15 and s >> 12):
            continue
        # Raw names 0..7 on rows and 8..15 on columns, in public order.
        needs = []
        for b in range(2):
            r = [i for i in SHORE if s & (1 << (4*b+i))]
            c = [i for i in SHORE if s & (1 << (8+4*b+i))]
            if r and c:
                needs.append((b, rectangle(r, c), len(r)+len(c)))
        assert len(needs) == 1
        b, area, n = needs[0]
        choices = frozenset((b, w) for w in WORDS if w & area == w)
        assert len(choices) == (1, 6, 21, 56)[n-5]
        assert all(any(x & i and x & j for _, x in choices)
                   for i, j in product(bits(area), repeat=2))
        menus[s] = b, area, n, choices
    assert len(menus) == 440
    singleton = {}
    for s, (b, area, size, choices) in menus.items():
        if size == 5:
            (w,) = choices
            assert w not in singleton
            singleton[w] = s
    assert len(singleton) == 112
    # A choice for one output must work on ALL masks admitting that
    # output. The containment above ensures this. Distinct actual replies
    # can always be separated by a single such function on output names.
    for u, v in combinations(menus, 2):
        assert len(menus[u][3] | menus[v][3]) > 1
    # Both endpoints of each ordered pair of required cells were included
    # in some extraction of the top label. Count these tests.
    pairs = sum(area.bit_count()**2 for _, area, _, _ in menus.values())
    print("raw local sizes", Counter(v[2] for v in menus.values()),
          "ordered cell pairs", pairs, "separated labels", len(menus)*(len(menus)-1)//2)
    return menus


def ideals(menus):
    counts = defaultdict(set)
    for b, w, n, _ in menus.values():
        counts[w.bit_count()].add(w)
    # The maps used before the residual test are exactly the positive
    # principal upsets of W and V. All outcomes on any comparable pair
    # of masks reduce to two Boolean truth changes and two residual ranks.
    groups = {}
    for size, areas in sorted(counts.items()):
        w = next(iter(areas))
        domain = sum(x & w != w for x in range(F+1))
        assert domain == (1 << 16) - (1 << (16-size))
        groups[size] = (len(areas), domain)
    assert groups[4] == (8, 61440) and groups[6] == (48, 64512)
    for x, y, xx, yy in product(range(2), repeat=4):
        if xx > x or yy > y:
            continue
        for i in range(1, 16):
            for j in range(1, i+1):
                for swap in (0, 1):
                    if i == j and swap:
                        continue
                    lo = 15 if swap else 14
                    above = (17, 0) if x else (16, 1) if y else (i, 14)
                    below = (17, 0) if xx else (16, 1) if yy else (j, lo)
                    assert above[0]-below[0] >= int(above[1] != below[1])
    print("raw cell counts, shapes and ideal sizes", groups)


if __name__ == "__main__":
    relation = levels()
    classify(relation)
    ideals(raw_menu())
