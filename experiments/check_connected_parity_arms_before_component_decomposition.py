"""Keep the opposite-trigger obstructions connected after the common pins."""
from itertools import product

from check_conflict_first_splits_with_one_hole_per_parity_component import (
    attempt, close, earlier, elim, first, gate_polys, growing, pair, raw, safe,
)


def dense(m, yes):
    n,B,F,H = growing(m, yes, True)
    # The i sites are complemented on these lists, so sign 0 triggers equality.
    for j in range(m):
        token = 1 << (2 + 2*m + 6*j + 4)
        for h in range(m):
            if h != j:
                u = 1 << (2 + 2*h)
                add = pair(token,0,u,2*u,0)
                H.extend(add)
                F.extend(add)
    H.sort(key=lambda row: tuple(raw.bits(row[0])))
    return n,B,F,H


def check(m, yes):
    n,B,F,H = dense(m, yes)
    assert len(H) == 38*m + 48 + 2*m*(m-1)
    assert len(F) == len(H)-m
    z = sum(1 << (2+2*m+6*j+4) for j in range(m))
    assert all((s & ~B & ~(v^z)).bit_count() <= 1 for s,v in F)
    if m <= 3:
        assert close(n,F)[0] == set(H)
    system = raw.links(n,H)
    assert all((C&B).bit_count() <= 1 for C in raw.parts(system))
    assert safe.unavoidable(n,system) == B
    # Exact private q-Horn obstruction on four sites, before any unit preprocessing.
    for j in range(m):
        y = 1 << (2+2*m+6*j+1)
        sites = [y,4*y,8*y,16*y]  # y,s,i,v
        obstruction = pair(8*y,1,y,4*y,1)+pair(8*y,0,y,16*y,0)
        assert set(obstruction) <= set(H)
        assert not any(all(sum((2-a if v&i else a) for i,a in zip(sites,w) if s&i)<=2
                           for s,v in obstruction) for w in product(range(3),repeat=4))
    slow,fast = {},{}
    answer,w = safe.decide(n,H,3,fast,cap=3)
    assert answer == ("YES" if yes else "NO")
    if w is not None:
        assert all(w & s != v for s,v in F)
    assert first.decide(n,H,3,slow)[0] == answer
    assert slow["width"] == 3*m+1 and slow["nodes"] >= (1<<m)
    assert fast["ranks"] == [1,1,1] and fast["fixed"] == 2*m
    assert earlier(n,H,3)[0] == attempt(n,H,0)[0] == "OPEN"
    assert elim(n,gate_polys(n,H))[0] == "OPEN"
    assert attempt(n,H,3)[0] == answer
    print("connected",m,n,len(F),len(H),answer,slow["nodes"],fast["cases"])


if __name__ == "__main__":
    for count in (1,2,3,5,8):
        for sign in [False, True]:
            check(count,sign)
