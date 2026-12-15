"""Independent direct coverage and degree controls."""
from itertools import combinations, product
from random import Random

from complete_the_signed_triples_by_cubic_linear_algebra import cubic
from forcing_every_surviving_triple_in_the_twisted_colouring import triples
from rainbow_matchings_in_the_compact_sat_source import projection
from three_shore_exact_covers_from_equal_kernel_columns import incidence_rows


def fixture(q,s,planted=True):
    r = Random(s)
    L = [list(range(q))*(2 if planted else 3) for _ in range(3)]
    for a in L:
        r.shuffle(a)
    T = list(zip(*L))
    if planted:
        T += [(i,i,i) for i in range(q)]
    r.shuffle(T)
    return T


def small():
    count = [0]*4
    for q in range(1,7):
        for s in range(50):
            T = fixture(q,s,bool(s%2))
            rows = incidence_rows(T,q)
            J = [set(L) for L in product(*rows[:q])
                 if all(len({T[i][j] for i in L})==q for j in (1,2))]
            for pin in [(),(s%(3*q),)]:
                truth = {frozenset(R) for R in J if set(pin)<=R}
                for cap in (2,3):
                    result = cubic(T,q,pin,cap)
                    count[0] += 1
                    if result is None:
                        count[1] += 1
                    else:
                        assert len(result)==len(truth) and set(map(frozenset,result))==truth
                        count[2+bool(result)] += 1
    print("direct, outside, empty, verified",count)


def projections(T,pin):
    U = [t for t in T if all(x!=y for x,y in zip(t,T[pin]))]
    assert all(len({t[j] for t in U})==len(T)//3-1 for j in range(3))
    for a,b in combinations(range(3),2):
        pair,_ = projection(U,range(len(U)),a,b)
        assert len(pair)==len(T)//3-1
    return U


def base():
    T = fixture(16,134)
    U = projections(T,7)
    assert len(U)==42
    Z = [2,0,1,1,0,-2,-1,0,0,3,1,0,0,1,1,0,0,1,1,0,0,1,0,0,-2,0,0,2,1,0,1,1,-1,1,1,1,-1,0,0,0,0,1]
    P = [3,2,3,1,2,2,1,3,4,3,2,3,1,2,4,3,2,2,2,1,3,3,4,1,1,2,1,3,1,1,2,3,2,1,3,1,1,2,2,3,2,2]
    assert min(P)>0 and min(Z)<0 and len(P)==len(Z)==len(U)
    for k in range(3):
        for x in {t[k] for t in U}:
            for scale,B in [(1,Z),(6,P)]:
                assert sum(B[i] for i,t in enumerate(U) if t[k]==x)==scale
    history = []
    (J,) = cubic(T,16,cap=2,log=history)
    assert 7 not in J and 42 in J
    print("positive and signed",sorted(J),history[0])
    D = triples()
    assert len(projections(D,1))==119
    for p in [(),(0,),(1,)]:
        for k in (2,3):
            L = []
            W = cubic(D,42,p,k,L)
            print("twist",p,k,L)
            if k==2:
                assert W is None and not L[0][-1]
            else:
                assert [sum(i in J for J in W) for i in range(3)]==(
                    [13,0,22] if not p else [13,0,0] if p==(0,) else [0,0,0])


if __name__=="__main__":
    small()
    base()
