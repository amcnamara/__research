"""Read the all-opposite terminal and the split caused by omitting PPPP.

Check every possible orientation and the independent layer table with
one guard family omitted. Heights here apply to the induced comparison.
"""

from collections import Counter
from itertools import product

from check_the_two_hall_layers_above_their_first_forced_meets import (
    BITS, COST, D, ENDS, F, H, P, Q, RIGHT, SWITCH, U, V, charts, le, legal, parents,
)
from check_guarded_switch_replacement_on_the_sixty_hall_profiles import points


def active(t,live):
    return frozenset(i for i,(g,b) in enumerate(zip(t,live,strict=True)) if g == b)


def components(vertices,hit):
    # Refining by a shared live symbol preserves both extensions.
    pending = set(vertices)
    groups = []
    while pending:
        part = {pending.pop()}
        while True:
            links = {v for v in pending if any(hit[v] & hit[x] for x in part)}
            if not links:
                break
            pending -= links
            part |= links
        groups.append(part)
    return groups


def profiles():
    seen = Counter()
    separated = Counter()
    extension = [(t,tuple(u for u in ENDS if le(t,u)))
                 for group in charts(None) for t in group]
    split = set()
    for live in product(BITS,repeat=6):
        opposite = tuple(Q if b == P else P for b in live)
        hit = {v:active(v,live) for v in ENDS}
        for t,vs in extension:
            guarded = any(g not in (P,Q,D) for g in t)
            groups = components(vs,hit)
            isolated = int(opposite in vs)
            n = len(groups)-isolated
            seen[guarded,n,isolated] += 1
            if len(groups)>1:
                assert opposite in vs and {opposite} in groups
                assert not any(g & ~b == 0 and g != D for g,b in zip(t,live))
            if n>1:
                assert guarded and n == 2 and len(vs) == 3
                assert sum(g == D for g in t[:4]) == 2
                assert all(live[i] == P for i in range(4) if t[i] == D)
                split.add((live,t))
            # Test both ordinary/switch choices on each independent class.
            for flags in product((0,1),repeat=len(groups)):
                switched = {v for f,c in zip(flags,groups,strict=True) if f for v in c}
                if 0 < len(switched) < len(vs):
                    assert opposite in vs
                    separated[guarded,opposite in switched] += 1
                if vs and not switched and opposite not in vs:
                    assert any(len(hit[v]) >= 2 for v in vs)
    assert seen == {(False,1,0):9040, (False,1,1):1200, (True,1,0):86328,
                    (True,1,1):5152, (True,2,1):168, (True,0,0):512}
    assert len(split) == 168
    print("Guard, active components, opposite terminal", seen)
    print("Mixed status rows by guard and opposite status", separated)
    return split


LIVE = P,P,Q,Q,P,P
TEST = D,D,P,P,Q,381
X = P,Q,P,P,Q,Q
Y = Q,P,P,P,Q,Q
Z = Q,Q,P,P,Q,Q
EXCEPTIONS = {X:V,Y:U}
SKIP = 5,1  # block six at 502


def entry(t,s):
    if t[-1] == F:
        return 28,H
    if t in EXCEPTIONS:
        return 27,EXCEPTIONS[t]
    affected = [u for u in EXCEPTIONS if le(t,u)]
    if not affected:
        return 26+s,SWITCH if s else RIGHT
    mark = bool(active(t,LIVE))
    if le(TEST,t):
        if mark:
            assert len(affected) == 1
            return 27,EXCEPTIONS[affected[0]]
        return 26,RIGHT
    return 24+s+mark,SWITCH if s else RIGHT


def witness(split):
    assert (LIVE,TEST) in split
    table = {t+(s,):entry(t,s) for t in points(SKIP) for s in (0,1)}
    assert len(table) == 4640
    assert [v for v in ENDS if le(TEST,v)] == [X,Y,Z]
    assert [table[v+(1,)][1] for v in (X,Y,Z)] == [V,U,SWITCH]
    assert [table[v+(0,)][1] for v in (X,Y,Z)] == [V,U,RIGHT]
    assert table[TEST+(0,)] == table[TEST+(1,)] == (26,RIGHT)
    assert [v for v in ENDS if table[v+(1,)][1]!=SWITCH] == [X,Y]
    assert [active(v,LIVE) for v in (X,Y,Z)] == [{0},{1},set()]
    for i,b in enumerate(LIVE):
        t = tuple(b if j == i else D for j in range(6))
        k,w = table[t+(1,)]
        assert k >= 26 and w == SWITCH
    stats = Counter()
    for t,(h,w) in table.items():
        assert legal(t,w)
        floor = sum(COST[g] for g in t[:6])+t[-1]
        assert floor+(t[5] == F) <= h <= floor+3
        for parent in parents(t):
            if parent not in table:
                continue
            k,u = table[parent]
            assert h+(w!=u) <= k
            stats["pairs"] += 1
            stats["different"] += w != u
            stats["voluntary"] += w != u and legal(t,u)
    assert stats == dict(pairs=148143,different=83359,voluntary=1356)
    highs = Counter((s,sum(table[m+(s,)][0]>=26+s for m in group))
                    for group in charts(SKIP) for s in (0,1))
    assert sum(highs.values()) == 380 and min(k for _,k in highs) == 6
    # Old disabled name cannot survive the missing guard. Check a
    # physical loss, even though the conditional obstruction allows
    # changing every disabled answer and every intermediate level.
    assert not legal((D,D,D,D,D,502,0),RIGHT)
    print("Original names",len(table),stats,"highs",highs)


if __name__ == "__main__":
    witness(profiles())
