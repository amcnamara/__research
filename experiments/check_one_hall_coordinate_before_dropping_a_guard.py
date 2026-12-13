"""The unguarded orientation survives, even after its ten favorite losses.

A two-test obstruction uses just 23 endpoint classifications and the
unguarded predecessor of a guarded input. It does not fix an orientation
or a single intermediate word. No SAT, search or negative oracle needed.
"""

from collections import Counter
from itertools import combinations, product

from check_the_two_hall_layers_above_their_first_forced_meets import (
    ABC, BITS, COST, D, ENDS, F, H, KEEP, P, Q, RIGHT, SWITCH, TERMS,
    U, UNPAID, V, charts, fits, label, le, legal, mask, parents, payment,
    requirements,
)

CODE = "FFFFFFFFFFFFDDDFFFDFFFAFFFDFAABDAFDFAFAFAFDFAADDFFDFFFAFFFDF"
THIN = "--F--F-F----D--F--DF--AF--DFA--D-F--A-----D-A---F-D---AF-FD-"
LIVE = (P,Q,P,Q,Q,Q)
LOSS_SIDE = (Q,Q,P,Q,P)


def initial():
    earlier = [m for m in product(TERMS,repeat=5) if any(le(m,x) for x in KEEP)]
    table = {m+(F,s): (label(m,F,s) if le(m,UNPAID) else (28,H))
             for m,s in product(earlier,(0,1))}
    for t,ch in zip(ENDS,CODE,strict=True):
        i = "ABCDEF".index(ch)
        w = ABC[i % 3]
        table[t+(1,)] = 27, SWITCH if i >= 3 else w
        table[t+(0,)] = (26 if i >= 3 else 27), w
    assert Counter(CODE) == dict(A=10,B=1,D=12,F=37)
    payment({UNPAID})
    for z in BITS:
        assert table[UNPAID+(z,1)] == (27,SWITCH)
        assert table[UNPAID+(z,0)] == (26,RIGHT)
    return table


def live(t):
    return any(a == b for a,b in zip(t,LIVE,strict=True))


def assign():
    table = initial()
    losses = set()
    for group in charts(None):
        for t in group:
            a,b = requirements(table,t)
            up, down = fits(a,t,1), fits(b,t,0)
            default = next(w for w in (V,U) if legal(t+(0,),w))
            if all(g in TERMS for g in t) and live(t) and not up:
                # Force the common live name V at 26. Some originally
                # possible disabled highs now have to cost only 25.
                down = not b or b == {V}
                assert default == V
                if t[0] == P:
                    losses.add((502,)+t[1:])
            u = next(iter(a),default)
            v = next(iter(b),default) if down else default
            table[t+(0,)] = (26 if down else 25), v
            table[t+(1,)] = (27,u) if up else (26,v)
    assert len(table) == 3800
    for t in product(TERMS,repeat=6):
        if t.count(D) < 4:
            continue
        a,_ = requirements(table,t)
        table[t+(0,)] = 24+live(t), V
        table[t+(1,)] = (27,next(iter(a))) if len(a) == 1 else (25+live(t),V)
    # Include all ten losses and the six restrictions obtained by
    # retaining at most one of their two remaining single punctures.
    below = {(502,)+z for z in product(*[(D,b) for b in LOSS_SIDE])
             if z.count(D) >= 3}
    assert len(losses) == 10 and len(below) == 16
    assert losses == {z for z in below if z.count(D) == 3}
    for t in below:
        assert any(le(t,p) for p in losses)
        for s in (0,1):
            assert not legal(t+(s,),V)
            table[t+(s,)] = 24+s, U
    return table


def verify(table):
    assert len(table) == 3978
    counts = Counter()
    for t,(h,w) in table.items():
        assert legal(t,w)
        floor = sum(COST[i] for i in t[:6])+t[6]
        assert floor+(t[5] == F) <= h <= floor+3
        for p in parents(t):
            if p not in table:
                continue
            k,v = table[p]
            assert h+(w != v) <= k
            counts["pairs"] += 1
            counts["changes"] += v != w
            counts["voluntary"] += v != w and legal(t,v)
        if all(x in TERMS for x in t[:6]) and live(t[:6]):
            assert h > floor
            if h == floor+1:
                assert w == V
    assert counts == dict(pairs=94839, changes=69508, voluntary=11892)
    totals = Counter()
    for group in charts(None):
        for s in (0,1):
            high = [t for t in group if table[t+(s,)][0] >= 26+s]
            assert any(sum(x!=y for x,y in zip(u,v)) < 3
                       for u,v in combinations(high,2))
            totals[s,len(high)] += 1
    assert sum(totals.values()) == 400
    print(len(table), counts, sorted(totals.items()))


def short_certificate():
    # Use no prescribed test levels, choices of highs or anchor names.
    # A means ordinary, F switch to RIGHT, D switch to any other name.
    keep = {t:c for t,c in zip(ENDS,THIN,strict=True) if c != "-"}
    assert len(keep) == 23
    assert all(t[:5] != UNPAID and CODE[ENDS.index(t)] == c
               for t,c in keep.items())
    assert set(keep.values()) == set("ADF")
    assert sorted(COST[m] for m in (P,Q,D,381,502)) == [4]*5
    assert 381 & Q == 381 and 381 & D != D

    def above(t):
        return {c for v,c in keep.items() if le(t,v)}

    for a in BITS:
        anchor = mask((2,),(a,))
        outcomes = Counter()
        for row in product(BITS,repeat=3):
            if a == P:
                t = mask((2,3,5),row)
                parent = t
            else:
                t = mask((1,3,4),row,((2,381),))
                parent = mask((1,3,4),row,((2,Q),))
                assert not le(anchor,t)
            assert le(t,parent)
            assert above(t) == above(parent)
            offered = above(t)
            if {"D","F"} <= offered:
                outcomes["blocked"] += 1
            elif {"A","F"} <= offered and le(anchor,parent):
                # Conflicting enabled ancestors bound the parent at
                # 26. The disabled high inherits F through the parent.
                outcomes["force"] += 1
            else:
                outcomes["other"] += 1
        assert outcomes == dict(blocked=5, force=2, other=1)
        print("Second coordinate", a, outcomes)

        lost = []
        for b in BITS:
            t = mask((2,3,6),(a,b,P))
            offered = above(t)
            assert "A" in offered and ({"D","F"} & offered)
            assert le(anchor,t)
            child = mask((2,3),(a,b),((6,502),))
            assert le(child,t) and legal(t+(1,),RIGHT)
            assert not legal(child+(1,),RIGHT)
            assert sum(COST[g] for g in child)+1 == 25
            lost.append(child)
        assert [j for j,(p,q) in enumerate(zip(*lost)) if p!=q] == [2]
        assert [v[2] for v in lost] == list(BITS)

    # Size bound just for this certificate on CODE. At first branch
    # four P rows all need two endpoints, as one Q row is all F.
    # Second branch has a Q row without F, so seven pairs are needed.
    # Three rows fixed at 2=Q,3=P have D,F only, requiring an extra
    # ordinary endpoint to witness the corresponding 236 conflict.
    def letters(t):
        return {c for v,c in zip(ENDS,CODE,strict=True) if le(t,v)}

    assert letters(mask((2,3,5),(Q,Q,P))) == {"F"}
    upper = [letters(mask((1,3,4),row,((2,381),)))
             for row in product(BITS,repeat=3)]
    assert [i for i,x in enumerate(upper) if "F" not in x] == [4]
    assert all(upper[i] == {"D","F"} for i in (0,1,5))
    assert 4*2+7*2+1 == len(keep)


if __name__ == "__main__":
    verify(assign())
    short_certificate()
