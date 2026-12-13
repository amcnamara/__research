"""Retain paid and unpaid ancestors in a switched Hall comparison.

All induced-order comparisons on the 3,800 named words pass. Two
additional one-coordinate restrictions suffice to rule out the
terminal data, independently of the intermediate choices.
"""

from collections import Counter
from itertools import combinations, product

from check_a_virtual_answer_before_the_last_hall_puncture import KEEP as PROFILES
from check_guarded_switch_replacement_on_the_sixty_hall_profiles import charts, parents
from check_two_triples_linked_across_the_hall_switch import (
    BASE, BITS, COST, D, F, H, KEEP, MEET, OPPOSITE, P, PAID, Q, RIGHT,
    SWITCH, TERMS, TEST, U, UNPAID, V, label, le, legal, mask, payment,
)

# In lexicographic order P before Q on all retained terminal profiles.
# A,B,C mean first 46, first 54, sixth 46 in both layers.
# D,E,F keep that disabled word but use the switch when enabled.
CODE = "FFAFAADBBFCFDFDFFFAFFFDFFFFFCFDFFFDECADDDCDDAFDFFFDFFFDFFFFF"
ENDS = tuple(tuple(BITS[a-1] for a in v) for v in PROFILES)
ABC = (V, U, RIGHT)


def initial():
    prefixes = [m for m in product(TERMS,repeat=5) if any(le(m,x) for x in KEEP)]
    table = {m+(F,s): (label(m,F,s) if le(m,UNPAID) else (28,H))
             for m,s in product(prefixes,(0,1))}
    for t,ch in zip(ENDS,CODE,strict=True):
        i = "ABCDEF".index(ch)
        w = ABC[i % 3]
        table[t+(1,)] = 27, SWITCH if i >= 3 else w
        table[t+(0,)] = (26 if i >= 3 else 27), w
    payment({UNPAID})
    for m in KEEP:
        assert (table[m+(F,1)] == (28,H)) == (m in PAID)
    for i,j in combinations(range(5),2):
        m = tuple(Q if k in (i,j) else D for k in range(5))
        assert table[m+(F,1)] == (28,H)
    for m in (BASE,MEET):
        assert table[m+(F,1)] == (27,SWITCH)
        assert table[m+(F,0)] == (26,RIGHT)
    for z in BITS:
        assert table[UNPAID+(z,1)] == (27,SWITCH)
        assert table[UNPAID+(z,0)] == (26,RIGHT)
    assert Counter(CODE) == dict(A=6,B=2,C=4,D=14,E=1,F=33)
    return table


def requirements(table, q):
    above = [x for x in ENDS if le(q,x)]
    enabled = {table[x+(1,)][1] for x in above}
    switched = {table[x+(0,)][1] for x in above if table[x+(1,)][1] == SWITCH}
    return enabled, switched


def fits(words, q, s):
    return len(words) <= 1 and all(legal(q+(s,),w) for w in words)


def construct():
    table = initial()
    totals = Counter()
    for group in charts(None):
        highs = [[],[]]
        for q in group:
            a,b = requirements(table,q)
            up, down = fits(a,q,1), fits(b,q,0)
            default = next(w for w in (U,V) if legal(q+(0,),w))
            u = next(iter(a),default)
            v = next(iter(b),default) if down else default
            assert q+(0,) not in table and q+(1,) not in table
            table[q+(0,)] = (26 if down else 25), v
            table[q+(1,)] = (27,u) if up else (26,v)
            for s,flag in enumerate((down,up)):
                if flag:
                    highs[s].append(q)
        for s in (0,1):
            assert any(sum(x!=y for x,y in zip(a,b)) < 3
                       for a,b in combinations(highs[s],2))
        totals[tuple(map(len,highs))] += 1
    assert len(table) == 3800 and sum(totals.values()) == 200
    print("Tests with given numbers of disabled and enabled highs", sorted(totals.items()))
    return table


def compare(table):
    counts = Counter()
    for q,(k,w) in table.items():
        assert legal(q,w)
        floor = sum(COST[i] for i in q[:6])+q[6]
        assert floor + (q[5] == F) <= k <= floor+3
        for g in parents(q):
            if g not in table:
                continue
            r,v = table[g]
            assert k + (w != v) <= r
            counts["pairs"] += 1
            counts["changes"] += w != v
            counts["voluntary"] += w != v and legal(q,v)
    assert counts == dict(pairs=71211, changes=52568, voluntary=10152)
    print("Numbered comparisons", len(table), counts)


def census(table):
    counts = {}
    for t,g in ((TEST,D), (OPPOSITE,D), (TEST,381), ((2,3,4),381)):
        totals = Counter()
        for row in product(BITS,repeat=3):
            q = mask(t,row, () if g == D else ((1,g),))
            a,b = requirements(table,q)
            totals["enabled"] += fits(a,q,1)
            totals["disabled"] += fits(b,q,0)
            totals["both"] += fits(a,q,1) and fits(b,q,0)
            # If all switched endpoints could use a fresh disabled
            # witness here, the SAME legal fallback works for all.
            assert any(legal(q+(0,),w) for w in ABC)
        counts[t,g] = tuple(totals[k] for k in ("enabled","disabled","both"))
    assert list(counts.values()) == [(4,3,2), (2,3,0), (4,4,2), (4,3,1)]
    print("Enabled, disabled and joint highs", counts)


def forced_meets():
    # Forget ALL choices at the triple tests and start from endpoints.
    table = initial()
    forced = {}
    for axes in ((1,2,3), (1,3,4), (3,4,6)):
        possible = {}
        for row in product(BITS, repeat=3):
            t = mask(axes,row)
            a,b = requirements(table,t)
            if fits(b,t,0):
                possible[row] = a,b
        assert len(possible) == 2
        for row,(a,b) in possible.items():
            if len(a) > 1:
                assert SWITCH in a and len(b) == 1
                # A disabled high must equal the switched terminals'
                # disabled reply. Distinct enabled parents force the
                # enabled level down to 26 as well, hence that reply.
                forced[axes,row] = next(iter(b))
    assert len(forced) == 5
    for sign,other in ((P,((3,4,6),(P,P,P))), (Q,((1,2,3),(Q,P,Q)))):
        ref = ((1,3,4),(P,sign,Q))
        assert forced[ref] == RIGHT and forced[other] == V and V != RIGHT
        x,y = mask(*ref), mask(*other)
        low = tuple(a & b for a,b in zip(x,y))
        assert low == mask((3,), (sign,))
        assert sum(COST[a] for a in low)+1 == 25
        assert low+(1,) not in table
    print("Two opposite floor meets forced by five equal-level names", forced)


if __name__ == "__main__":
    control = construct()
    compare(control)
    census(control)
    forced_meets()
