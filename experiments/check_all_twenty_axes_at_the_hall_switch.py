"""Every unguarded binary projection in a two-layer permission comparison.

Use decimal masks except for the six-bit *indices* of the seven minority
replies. At those indices 0 indicates P and 1 indicates Q, in axis order.
The proof checker uses actual twenty-sets throughout. No solver required.
"""

from collections import Counter
from itertools import combinations, product

from check_two_triples_linked_across_the_hall_switch import (
    BITS, COST, D, F, H, KEEP, LEFT, P, PAID, Q, RIGHT, SWITCH, TERMS, TEST, U,
    UNPAID, V, complementary_bound, label, le, legal, mask, prices, project,
)


AXES = range(1, 7)
EXTENSIONS = tuple(m+(z,) for m,z in product(sorted(KEEP), BITS))
MINORITY = frozenset(tuple(BITS[int(i)] for i in row) for row in
                    ("110110", "100000", "011110", "011111", "010111", "001111", "000111"))


def ordinary(t):
    if t == UNPAID+(Q,):
        return RIGHT
    return V if t in MINORITY else U


def enabled(t):
    return SWITCH if t[1] == t[2] == t[5] == P else ordinary(t)


def complete(m, z, switch):
    if z == F:
        return label(m, z, switch) if le(m, UNPAID) else (28, H)
    t = m+(z,)
    if t in EXTENSIONS and z == P and not switch:
        return 26, ordinary(t)
    words = {enabled(x) for x in EXTENSIONS if le(t,x)}
    assert words
    if len(words) == 1 and RIGHT not in words:
        w, = words
        if switch or z == Q:
            return 27, w
        if w != SWITCH:
            return 26, w
    return (26, RIGHT) if switch or z == Q else (25, LEFT)


def construct():
    prefixes = [m for m in product(TERMS, repeat=5) if any(le(m,x) for x in KEEP)]
    table = {m+(z,s): complete(m,z,s)
             for m,z,s in product(prefixes, (F,P,Q,D), (0,1))}
    assert len(table) == 1920
    prices(table)
    return table


def comparable(table):
    count = Counter()
    for g,(k,w) in table.items():
        assert legal(g,w) and 0 <= w < 1 << 38
        floor = sum(COST[r] for r in g[:6]) + g[-1]
        assert floor + (g[5] == F) <= k <= floor+3
        parents = [tuple(a for a in TERMS if a & h == h) for h in g[:5]]
        parents.append(tuple(a for a in (F,P,Q,D) if a & g[5] == g[5]))
        parents.append(tuple(range(g[6],2)))
        for q in product(*parents):
            if q[:4] == (P,)*4:
                continue
            r,v = table[q]
            assert k+(w != v) <= r, (g,q)
            count["pairs"] += 1
            count["changes"] += (w != v)
            count["voluntary"] += (w != v and legal(g,v))
    print("Input words and original comparisons", len(table), count)


def hit(rows):
    # One complete binary edge inside a high set.
    return any(sum(a != b for a,b in zip(x,y)) == 1 for x,y in combinations(rows, 2))


def projections(table):
    complementary_bound()
    histogram = Counter()
    for t in combinations(AXES, 3):
        high, common = project(table, t)
        for s in (0,1):
            assert hit(high[s])
            histogram[s,len(high[s])] += 1
        if t == TEST:
            assert high[1] == {(P,P,P), (P,Q,P)}
            assert common == {(P,Q,P): {U}}
        if t == (1,5,6):
            assert high[1] == {(Q,P,Q),(Q,Q,Q)}
    print("Numbers of highs, disabled and enabled", histogram)

    # If the only two highs are antipodal then the low set itself
    # has all pair settings and at least three copies of every bit.
    rows = set(product(BITS,repeat=3)) - {(P,P,P), (Q,Q,Q)}
    assert all(len({(r[i],r[j]) for r in rows}) == 4
               for i,j in combinations(range(3),2))
    assert all(sum(r[i] == b for r in rows) == 3 for i,b in product(range(3), BITS))


def prices_of_the_names(table):
    differs, switches, distance = set(), set(), 0
    for t in EXTENSIONS:
        if t[:5] not in PAID:
            continue
        off, on = [table[t+(s,)][1] for s in (0,1)]
        assert off == ordinary(t) and on == enabled(t)
        assert {off, on} - {SWITCH} == {ordinary(t)}
        if U not in (off,on):
            differs.add(t)
        if on == SWITCH:
            switches.add(t)
        distance += min((u ^ U).bit_count() for u in (off,on) if u != SWITCH)
    assert differs == MINORITY and len(differs) == 7
    assert {tuple(t[i-1] for i in TEST) for t in differs} == (
        set(product(BITS,repeat=3)) - {(P,Q,P)})
    assert len(switches) == 5 and distance == 14
    print("Paid switch replies, omitted U, Hamming cost", len(switches), len(differs), distance)


def guard(table):
    # Delete one more permission at Q in coordinate 1. At each
    # candidate 234 high there is a level-27 ancestor requiring U,
    # or two distinct names with level at most 27.
    assert Q ^ 381 == 128 and COST[381] == 4
    tests = Counter()
    for row in product(BITS,repeat=3):
        child = mask((2,3,4), row, ((1,381),))
        upper = [table[t+(1,)] for t in EXTENSIONS if le(child,t)]
        assert upper and all(k == 27 for k,w in upper)
        names = {w for k,w in upper}
        assert len(names) >= 2 or all(not legal(child+(1,), w) for w in names)
        tests[len(names)] += 1
    print("Distinct enabled terminal names above each 234 test after 381", tests)


if __name__ == "__main__":
    data = construct()
    comparable(data)
    projections(data)
    prices_of_the_names(data)
    guard(data)
