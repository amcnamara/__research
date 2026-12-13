"""Two earlier forced replies, and a partial table on their true predecessors."""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import or_

from check_one_missing_prefix_on_six_aligned_hall_pairs import BITS, MASK, host, lift, set_bits
from check_the_price_gap_on_six_free_hall_blocks import COST, WORDS, reports, common


X = tuple(product(BITS, repeat=5))
J = tuple(combinations(range(5), 2))
E = sum(1 << z for z, x in enumerate(X) if x[:4] == (1,)*4)
ALL = (1 << len(X))-1


def patterns(indices):
    for y in product(BITS, repeat=len(indices)):
        yield sum(1 << z for z, x in enumerate(X) if tuple(x[i] for i in indices) == y)


def connected():
    # Every two positions have a common predecessor outside the omission
    # when they are disjoint and their union covers the fifth position.
    seen = {J[0]}
    for _ in J:
        seen |= {p for p in J if any(len(set(p + q)) == 4 and 4 in p + q for q in seen)}
    assert seen == set(J)
    links = 0
    for a, b in combinations(J, 2):
        if len(set(a+b)) == 4 and 4 in a+b:
            for x, y in product(patterns(a), patterns(b)):
                assert x & y & ~E
                links += 1
    print("Pairs of positions, verified shared extensions", len(seen), links)


def projected():
    cases = Counter()
    squares = [tuple(patterns(p)) for p in J]
    for k in range(5):
        relevant = [s for j, s in zip(J, squares, strict=True) if k not in j]
        for fixed in patterns((k,)):
            for selected in product(*relevant):
                pieces = [s & fixed & ~E for s in selected]
                if any(s.bit_count() == 4 for s in pieces):
                    cases["complete square"] += 1
                else:
                    cover = reduce(or_, pieces)
                    assert all(c & cover for square in relevant for c in square)
                    cases["all pair projections"] += 1
    assert cases.total() == 40960
    print("Hostile position and sign with every pair choice", dict(cases))

    sizes = Counter(2*(reduce(or_, row) & ~E).bit_count() for row in product(*squares))
    assert min(sizes) == 48 and sizes.total() == 4**10
    print("Sixth-loss coverage from the ten choices alone", dict(sorted(sizes.items())))


def before(x):
    # The domain ends at the fifth stage except at eight missing
    # terminal corners. Earlier full blocks use the first row and
    # all three columns. At the omissions use the first favorite.
    d = len(x)
    old = (0, 54)
    if d < 4:
        return 32-d, (d, 57)
    if x[:4] == (1,)*4:
        return 28, old
    if d == 4:
        return (28, (4, 57)) if 2 in x else (27, (5, 57))
    if x[:4] == (1, 1, 1, 2):
        return 27, old
    assert d == 5
    return (27, (5, 57)) if 2 in x[:3] or x[3] == 1 else (26, old)


def partial():
    assert all(w in WORDS[511] and all(w not in WORDS[MASK[b]] for b in BITS)
               for w in (57,))
    assert all(any(all(w not in WORDS[511 ^ (1 << i)] for i in (p, q))
                   for p, q in combinations(range(9), 2) if p//3 == q//3 or p%3 == q%3)
               for w in reports(511))
    assert all(54 in common(MASK[j]) for j in (0, 1))
    inputs = [x for d in range(6) for x in product(range(3), repeat=d)]
    inputs += [(1, 1, 1) + x for x in product(BITS, repeat=3)]
    legal = host([3]*6)
    rows = []
    for x in inputs:
        gs = tuple(MASK[i] for i in x) + (511,)*(6-len(x))
        rank, (tag, w) = before(x)
        assert rank >= sum(COST[g] for g in gs) + int(len(x) < 6) + int(len(x) < 4)
        word = lift(18, 3*tag, 3, w)
        assert word.bit_count() == 19
        assert all(legal(gs, a, b) for a, b in combinations(set_bits(word), 2))
        rows.append((gs, rank, word))

    tests = changes = voluntary = 0
    for (s, level, u), (t, cost, v) in product(rows, repeat=2):
        if not any(y & ~x for x, y in zip(s, t, strict=True)):
            assert cost + (u != v) <= level, (s, level, u, t, cost, v)
            tests += 1
            changes += u != v
            voluntary += u != v and all(legal(t, a, b) for a, b in combinations(set_bits(u), 2))
    assert len(rows) == 372 and voluntary
    print("True nineteen-name inputs, comparable pairs, changes, voluntary", len(rows),
          tests, changes, voluntary)

    # Keep both charged projections and every comparison down to their
    # partial intersections. The remaining terminal profiles are open.
    for i in range(4):
        x = [0]*4
        x[i] = 2
        assert before(tuple(x)) == (28, (4, 57))
    for i, j in J:
        x = [0]*5
        x[i] = 2 if i < 3 else 1
        x[j] = 2
        assert before(tuple(x)) == (27, (5, 57))
    for x in X:
        assert (before(x)[1] == (5, 57)) == (x[:3] != (1,)*3)
    assert all(before(x)[0] > 26 for x in inputs if len(x) == 6)
    assert ALL.bit_count() == 32 and E.bit_count() == 2


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    connected()
    projected()
    partial()
