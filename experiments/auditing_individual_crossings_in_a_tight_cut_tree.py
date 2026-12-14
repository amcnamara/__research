"""Literal matching truth and all odd shores, with identified parallel edges."""
from collections import Counter
from itertools import combinations
from random import Random

import networkx as nx

from keeping_the_actual_matching_edge_across_every_tight_cut import (
    compute,factors,neighbors,parts,tight)


def all_pm(V,A):
    if not V:
        yield ()
        return
    x=min(V)
    for j,(u,v) in A.items():
        if x in (u,v) and u in V and v in V:
            for J in all_pm(V-{u,v},A):
                yield J+(j,)


def cuts(V,A,M):
    for k in range(3,len(V)//2+1,2):
        for S in combinations(sorted(V),k):
            D={j for j,(u,v) in A.items() if (u in S)!=(v in S)}
            if all(len(D.intersection(L))==1 for L in M):
                return True
    return False


def check_factor(F,last):
    G=neighbors(F)
    V=set(G)
    M=list(all_pm(V,F))
    assert M and set().union(*M)==set(F)
    has=cuts(V,F,M)
    if last:
        assert not has
        return
    T=tight(G)
    assert bool(T)==has
    if T:
        name,S=T
        assert 3<=len(S)<=len(V)-3
        assert all(sum((a in S)!=(b in S) for a,b in (F[j] for j in L))==1
                   for L in M)


def c3():
    A={i:(i,(i+1)%6) for i in range(6)}
    sides=[]
    for X in ({0,1,2},{3,4,5}):
        F={i:(a if a in X else 6,b if b in X else 6)
           for i,(a,b) in A.items() if a in X or b in X}
        counts={}
        for J in all_pm(X|{6},F):
            j,=set(J)&{2,5}
            counts[j]=len(set(J)&{0,4})
        sides.append(counts)
    l,r=sides
    assert l==r=={2:1,5:0}
    assert {l[i]+r[j] for i in l for j in r}=={0,1,2}
    assert {l[i]+r[i] for i in l}=={0,2}
    E=[(a,b,1 if i==0 else 2 if i==4 else 0) for i,(a,b) in A.items()]
    assert set(compute(6,E))=={0,3}
    print("six cycle",sides,"two marks",sorted(compute(6,E)))


def test(n,E,C):
    A={i:(a,b) for i,(a,b,c) in enumerate(E)}
    M=list(all_pm(set(range(n)),A))
    D={i:A[i] for i in set().union(*M)}
    if M and D:
        for S in parts(neighbors(D),range(n)):
            F={j:e for j,e in D.items() if e[0] in S}
            check_factor(F,False)
            for H in factors(F,None):
                check_factor(H,True)
    log=[]
    found=compute(n,E,log=log)
    assert found is not None
    for row in log:
        C[row[0]]+=1
    codes=set()
    for L in M:
        y=0
        for i in L:
            y^=E[i][2]
        codes.add(y)
    assert set(found)==codes
    C["matchings"]+=len(M)
    C["graphs"]+=1


if __name__=="__main__":
    c3()
    C=Counter()
    rng=Random(2612)
    for G in nx.graph_atlas_g():
        if len(G)%2:
            continue
        test(len(G),[(a,b,rng.randrange(4)) for a,b in G.edges()],C)
    for n in (4,6,8,10):
        for _ in range(140):
            edges=[]
            for a,b in combinations(range(n),2):
                if rng.randrange(5)<=1 or (a%2==0 and b==a+1):
                    edges.append((a,b,rng.randrange(4)))
                    if rng.randrange(4)==0:
                        edges.append((b,a,rng.randrange(4)))
            rng.shuffle(edges)
            test(n,edges,C)
    test(12,[(i,j,rng.randrange(4)) for i in range(6) for j in range(6,12)
             if i>=2 or j<9],C)
    assert all(C[k] for k in ("two","barrier","barrier-pair","Hall"))
    print("literal comparison",sorted(C.items()))
