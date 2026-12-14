"""Compare true low rows with the truncated trace list and its incidence cover."""
from itertools import combinations
from random import Random

from dense_marked_choices_on_long_alternating_routes import (
    complete_even,fano,parallel,plane,simple)
from listing_dense_vertex_rows_by_packing_public_columns import (
    basis,bits,detect,differences,low_trace,mixed,solver,star_cover,sum_at)


def sharp(n):
    return [[(4<<i)^i for i in range(4)]]+[
        [4<<a,4<<b,4<<c] for a in range(4) for b,c in combinations(range(4,n),2)]


def truth(D,h):
    rows=basis(sum(((x>>j)&1)<<i for i,x in enumerate(D))
               for j in range(max(D).bit_length()))
    n=len(rows)+1-h
    assert 2*len(D)%n==0
    Z=[0]
    for x in rows:
        Z.extend([v^x for v in Z])
    return sorted(v for v in Z if v and n*v.bit_count()<=2*len(D))


def calibration():
    D=differences(fano([range(7)]))
    assert len(truth(D,2))==21
    assert low_trace(D) is None and detect(D) is not None
    for z in (1,2,3):
        v=min(sum(((x&(a*4+z)).bit_count()&1) for x in D) for a in range(64))
        assert v==6
    print("Fano tie",len(D),len(truth(D,2)),flush=True)
    # Two extraneous bits supported on four vertices. Every nonzero coset
    # has five words at or below the vertex degree.
    for n in (8,11,14,23,37):
        D,P=mixed(differences(sharp(n)),37)
        log=[]
        W=low_trace(D,log=log,require_stars=False)
        assert len(W)==n+15 and sum(x.bit_count()==n-1 for x in W)==n+12
        if n<=14:
            assert W==truth(D,2)
        U,E,nodes=star_cover(D,W)
        assert all(x.bit_count()==2 for x in E)
        print("sharp",n,len(D),log[-1],nodes,len(basis(U+P)),flush=True)
    # Arbitrary mark pairs on the edges of a complete graph, retaining rank.
    rng=Random(73)
    tests=exceptions=0
    for n in range(7,12):
        for _ in range(60):
            D=[(4<<i)^(4<<j)^rng.randrange(4) for i,j in combinations(range(n),2)]
            if len(basis(D))!=n+1:
                continue
            W=low_trace(D,require_stars=False)
            assert W==truth(D,2) and n<=len(W)
            if len(W)>n+15:
                assert n==7
                exceptions+=1
                continue
            U,E,_=star_cover(D,W)
            assert len(U)==2 and len(basis(E))==n-1
            assert all(sum_at(E,z)==0 for z in solver(D)[1])
            tests+=1
    assert exceptions
    print("literal comparisons",tests,"boundary",exceptions,flush=True)


def trial(menus,tag):
    D,P=mixed(differences(menus),37)
    log=[]
    U,E,nodes=detect(D,log=log)
    n=len(basis(D))-1
    assert len(basis(U+P))==2 and nodes==1
    assert all(e.bit_count()==2 for e in E)
    assert log[-1][1]==n
    print("strict",tag,len(menus),len(D),n,2*len(D)//n,log[-1],flush=True)


if __name__=="__main__":
    calibration()
    trial(plane(),"Fano plane")
    for L,s in [(1,5),(2,6),(4,5)]:
        trial(parallel(L,s),("parallel",L,s))
    for L,t in [(0,3),(1,3)]:
        trial(simple(L,t),("simple",L,t))
