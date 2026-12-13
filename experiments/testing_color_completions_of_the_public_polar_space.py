"""Compare direct two-row determinants, the quotient graph, and Pfaffian masks.

The exponential oracle is used only on bounded controls. The wheel certificates
and the public solver use ordinary degree-three elimination.
"""

from collections import Counter
from itertools import combinations, product

from separating_a_public_filter_by_cubic_pfaffian_consequences import (
    masks, pfaffian, units)
from when_linear_pfaffians_expose_the_exceptional_row import criterion


def pairs(n):
    return [a|b for a,b in combinations(units(n),2)]


def quotient(n,free,on):
    """Return forced components and their inequalities, retaining loops."""
    parent = {i:i for i in units(n) if any(i&e for e in on)}

    def find(i):
        while parent[i]!=i:
            i = parent[i]
        return i
    for i,j in combinations(parent,2):
        if i|j not in on and i|j not in free:
            parent[find(i)] = find(j)
    roots = sorted({find(i) for i in parent})
    arcs = {(roots.index(find(i)),roots.index(find(j)))
            for i,j in combinations(parent,2) if i|j in on}
    return len(roots),arcs


def colorable(n,arcs):
    """Tiny brute oracle with no coloring library."""
    return any(all(a[i]!=a[j] for i,j in arcs) for a in product(range(3),repeat=n))


def determinants(n):
    """All determinants of two binary rows at n columns."""
    return {frozenset(e for e,(a,b) in zip(pairs(n),combinations(c,2))
                      if a and b and a!=b) for c in product(range(4),repeat=n)}


def census(n):
    full = determinants(n)
    count = Counter()
    for status in product(range(3),repeat=len(pairs(n))):
        free = {e for e,s in zip(pairs(n),status) if s==1}
        on = {e for e,s in zip(pairs(n),status) if s==2}
        v,arcs = quotient(n,free,on)
        possible = colorable(v,arcs)
        assert possible==any(on==d-free for d in full)
        linear,_ = criterion(units(n),sorted(free),on)
        eqs = [{e} for e in sorted(free)]+[on]
        if linear:
            assert not possible
            count["linear"] += 1
        elif possible:
            count["completable"] += 1
        else:
            assert not pfaffian(n,eqs)
            cubic = masks(n,eqs)
            assert cubic in ([],[1<<len(free)])
            count["cubic" if cubic else "unresolved"] += 1
    print("n, all supports, comparison",n,sum(count.values()),dict(count))
    return count


def wheel(r):
    """One tip per spoke. Distinct tips have prescribed determinant zero."""
    on = {(1<<i)|(1<<((i+1)%r)) for i in range(r)}
    on.update((1<<i)|(1<<(i+r)) for i in range(r))
    free = {e for e in pairs(2*r) if e&((1<<r)-1)}-on
    return free,on


def odd_hubs():
    for r in range(3,9):
        free,on = wheel(r)
        v,arcs = quotient(2*r,free,on)
        assert (v,len(arcs))==(r+1,2*r)
        assert colorable(v,arcs)==(r%2==0)
        rows = [{e} for e in sorted(free)]+[on]
        assert not pfaffian(2*r,rows)
        b = masks(2*r,rows)
        assert b==([1<<len(free)] if r%2 else [])
        print("rim, rows, mask",r,len(rows),b)


if __name__=="__main__":
    odd_hubs()
    assert census(4)==Counter(completable=653,linear=76)
    assert census(5)==Counter(completable=38391,linear=20598,cubic=60)
