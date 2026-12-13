"""Local height tests on six ordered blocks and a singleton.

Only the levels at retained terminals and the designated prefix
conditions are prescribed. The levels need not extend to a full policy.
"""

from collections import Counter
from itertools import combinations, product

from check_one_switch_before_the_six_block_hall_projection import (
    BASE, BITS, COST, D, F, H, KEEP, LEFT, MEET, P, PAID, Q, RIGHT, SWITCH,
    TERMS, U, UNPAID, V, label, le, legal, make_table, payment,
)

OVERLAP = (2, 3, 4, 6)
TEST = (2, 3, 6)
OPPOSITE = (1, 4, 5)


def mask(axes, row, fixed=()):
    data = dict(fixed)
    data.update(zip(axes, row, strict=True))
    return tuple(data.get(i, D) for i in range(1, 7))


def first_change():
    """First repair, leaving all old enabled entries unchanged."""
    table = make_table()
    costs = Counter()
    for row in product(TERMS, repeat=3):
        prefix = (D,) + row + (D,)
        for z, s in product(TERMS, (0, 1)):
            table[prefix+(z,s)] = label(prefix, z, s)
        if D not in row:
            names = Counter(table[m+(P,0)][1] for m in KEEP if le(prefix, m))
            costs[sum(names.values())-max(names.values())] += 1
    assert costs == {0: 1, 2: 7}
    for h in BITS:
        table[P,P,Q,P,h,P,0] = 26, V
        table[D,P,h,P,D,P,0] = 26, V
    return table


def second_label(g):
    """Two overlapping triples plus their other four-axis tests and 145."""
    m, z, s = g[:5], g[5], g[6]
    a = any(le(pattern, m) for pattern in
            ((P,D,D,P,D), (D,P,Q,P,D), (D,Q,Q,P,D)))
    b = le((D,Q,Q,D,D), m)
    c = m[3] == Q and Q in m[1:3]
    if z == F:
        return (28, H) if a or b or c else label(m,z,s)
    if a or (b and z == P):
        return (27 if s or z == Q else 26), V
    if z == Q and c:
        return 27, U
    if z == Q and m in PAID:
        return label(m,z,s)
    if z == P and s:
        if m in KEEP or m[1] == m[2] == P or (m[3] == Q and P in m[1:3]):
            return 27, SWITCH
    if z == P and not s and m in KEEP:
        return label(m,z,s)
    return (26, RIGHT) if s or z == Q else (25, LEFT)


def linked():
    table = first_change()
    for row, z, s in product(product(TERMS, repeat=3), TERMS, (0, 1)):
        table[mask(OPPOSITE,row,((6,z),))+(s,)] = None
    return {g: second_label(g) for g in table}


def compare(table, expected):
    c = Counter()
    for g, (k,w) in table.items():
        assert legal(g,w)
        floor = sum(COST[r] for r in g[:6]) + g[-1]
        assert floor + (g[5] == F) <= k <= floor+3
        for q, (l,v) in table.items():
            if le(q,g):
                assert k >= l + (v != w), (g,q,k,l,v,w)
                c["pairs"] += 1
                c["changes"] += v != w
                c["voluntary"] += v != w and legal(q,w)
    assert (len(table), c["pairs"], c["changes"], c["voluntary"]) == expected
    print("Named table", len(table), c)


def prices(table):
    payment({UNPAID})
    for m in (MEET, BASE):
        assert table[m+(F,1)] == (27, SWITCH)
        assert table[m+(F,0)] == (26, RIGHT)
    for i,j in combinations(range(5), 2):
        p = tuple(Q if k in (i,j) else D for k in range(5))
        assert table[p+(F,1)] == (28,H)
    for m in KEEP:
        for z,s in product((F,P,Q),(0,1)):
            # All retained levels, including both paths from
            # (F,1) via (F,0) or (z,1) to (z,0), agree exactly.
            k,w = table[m+(z,s)]
            assert k == label(m,z,s)[0]
            if z == F:
                assert w == label(m,z,s)[1]
            elif m in PAID:
                assert not legal(m+(z,s), H)
    assert table[UNPAID+(Q,1)][0] < 27


def paid_options(table, t):
    # Allow a free choice of either ordinary response at every
    # individual paid endpoint, independently for each test.
    sets = [{table[m+(z,s)][1] for s in (0,1)} - {SWITCH}
            for m, z in product(PAID, BITS) if le(t, m+(z,))]
    assert sets and all(sets)
    return set.intersection(*sets)


def project(table, axes, fixed=()):
    high, common = [set(),set()], {}
    for row in product(BITS, repeat=3):
        q = mask(axes, row, fixed)
        for s in (0,1):
            if table[q+(s,)][0] >= 26+s:
                high[s].add(row)
        if axes == TEST:
            options = paid_options(table,q)
            if options:
                common[row] = options
    assert min(map(len,high)) >= 2
    return high, common


def complementary_bound():
    """Intersect every candidate switch at 236 with every 145 high.

    A retained prefix charged at Q is ordinary at level 27 or below
    threshold. The layers have equal levels there even at UNPAID.
    """
    tests = {}
    for a in product(BITS, repeat=3):
        t = mask(TEST,a)
        if a[2] == Q:
            assert any(le(t,m+(Q,)) for m in PAID)
            continue
        compatible = []
        for b in product(BITS, repeat=3):
            y = mask(OPPOSITE,b)
            x = tuple(g | h for g,h in zip(t[:5],y[:5],strict=True))
            assert le(t,x+(P,)) and le(y,x+(P,)) and le(y,x+(Q,))
            if x in KEEP:
                assert label(x,P,1)[0] <= 27
                assert label(x,Q,1)[0] == label(x,Q,0)[0] <= 27
            else:
                assert x[:4] == (P,)*4
                compatible.append(b)
        tests[a] = set(compatible)
    assert {a for a in tests if tests[a]} == {(P,P,P)}
    assert tests[P,P,P] == {(P,P,P),(P,P,Q)}


def extension_limit(table):
    # Looking only at 156, an enabled high would have to keep
    # every name at a level-27 ancestor, with no cheaper ancestor.
    for row in product(BITS, repeat=3):
        target = mask((1,5,6), row) + (1,)
        above = {(h,w) for g,(h,w) in table.items() if le(target,g) and h <= 27}
        assert any(h < 27 for h,w in above) or len(above) > 1


def main():
    early = first_change()
    compare(early, (828,25431,16409,5814))
    prices(early)
    assert list(map(len,project(early,(2,3,4),((6,P),))[0])) == [2,8]
    for t in (D,Q):
        high, common = project(early, TEST, ((4,t),))
        assert not common and not high[0] & high[1]
    complementary_bound()
    table = linked()
    compare(table, (972,36315,26015,9644))
    prices(table)
    for fixed, value in product(OVERLAP,TERMS):
        axes = tuple(i for i in OVERLAP if i != fixed)
        project(table, axes, ((fixed,value),))
    high, common = project(table,TEST)
    other, _ = project(table,OPPOSITE)
    assert high[1] == {(P,P,P),(Q,Q,P)}
    assert high[0] & high[1] == {(Q,Q,P)}
    assert common == {(Q,Q,P): {V}}
    assert other[1] == {(P,P,P),(P,P,Q)}
    assert table[mask(TEST,(P,P,P))+(1,)] == (27,SWITCH)
    extension_limit(table)
    print("13 triple tests on each layer. Only common 236 choice", common)
    print("Enabled 156 highs still possible with these labels", 0)


if __name__ == "__main__":
    main()
