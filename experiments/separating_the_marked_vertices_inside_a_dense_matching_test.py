"""Check plane uniqueness and certify the all-matching extension after pins."""
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from regular_choices_with_all_matching_edges_live import (
    blow,check,literal,matching,menus,pull)
from collapsing_recovered_choice_groups_after_the_two_cut_checks import (
    basis,paired_graph,reduce_graph,totals)
from choosing_both_marks_after_conditioning_on_a_tight_cut import prepare
from dense_marked_choices_on_long_alternating_routes import complete_even
from forcing_matching_marks_with_an_odd_ring_after_removing_periods import four
from listing_dense_vertex_rows_by_packing_public_columns import (
    detect,differences,sum_at)


def prism():
    # Top 01 and bottom 45 are disjoint. They cannot both belong to a
    # perfect matching, since vertices 2 and 3 would be unmatched.
    return 6,[(0,1,1),(1,2,0),(2,0,0),(3,4,0),(4,5,2),(5,3,0),
              (0,3,0),(1,4,0),(2,5,0)]


def shear(M,seed):
    # Injective lower/upper changes and independent menu origins.
    rng=Random(seed)
    d=max(max(T) for T in M).bit_length()
    U=[1<<i for i in range(d)]
    for _ in range(2):
        for ix in (range(d),reversed(range(d))):
            S=[]
            for i in ix:
                S.append(U[i]^sum_at(S,rng.randrange(1<<len(S))))
            U=S
    assert len(basis(U))==d
    L=[rng.randrange(1<<d) for T in M]
    keys=[{sum_at(U,x)^a:x for x in T} for T,a in zip(M,L)]
    return keys,lambda y:sum_at(U,y)^reduce(xor,L,0),U[:2]


def avoid(n,E,N,F,labels):
    # One simultaneous set of internal decisions per pair of vertices.
    # Remove the endpoints of these decisions. Check all remaining possible
    # choices of external endpoint leave a perfect internal matching.
    H=2*(N//n//2)+1
    assert n*H==N
    L=(H+1)//2
    adj=[set() for _ in range(N)]
    for j,(a,b,c) in enumerate(F):
        if labels[j]<0:
            adj[a].add(b)
            adj[b].add(a)
    price=0
    cases=set()
    out=[0]*len(E)
    for i,j in combinations(range(N),2):
        taken=set()
        for a in (i,j):
            if a not in taken:
                b=min(adj[a]-taken)
                taken.update((a,b))
        count=out.copy()
        for k,(a,b,c) in enumerate(F):
            if labels[k]>=0 and not {a,b}&taken:
                count[labels[k]]+=1
        if not min(count):
            return i,j
        for v in range(n):
            X={a%H for a in taken if a//H==v}
            for port in set(range(1,L-1))-X:
                cases.add(tuple(sorted(X|{port})))
        price+=1
    for deleted in cases:
        B=sorted(set(range(H))-set(deleted))
        enc={a:i for i,a in enumerate(B)}
        A=[(enc[i],enc[j],0) for i in B for j in adj[i] if i<j and j in enc]
        assert matching(len(B),A)
    print("simultaneous pins",price,len(cases),flush=True)


def trial(g,seed):
    n,E=g()
    N,F,labels=blow(n,E,[3]*len(E))
    M=menus(N,F)
    keys,shift,plane=shear(M,seed)
    Q=[set(T) for T in keys]
    active=literal(n,E)
    assert sorted(active)==[0,1,2]
    log=[]
    K,B=paired_graph(Q,shift(0),log)
    assert len(basis(K+plane))==2
    assert log[-1][2][1]==len(F)
    result,trace=totals(N,B)
    assert result is None
    # All four demands induce the same incidence. Only tags change.
    for y in range(4):
        trace2=[]
        x=reduce_graph(N,B,K,shift(y),trace2)
        if x is False:
            assert y not in active
            continue
        assert y in active and reduce(xor,x,0)==shift(y)
        chosen=[keys[i][v] for i,v in enumerate(x)]
        A=sorted({(v>>2).bit_length()-1 for v in chosen})
        assert check(N,F,A)==y
        pull(n,E,F,labels,A)
    print("shifted",g.__name__,seed,n,N,len(F),log,trace,trace2,flush=True)
    assert avoid(n,E,N,F,labels) is None


if __name__=="__main__":
    for b in (6,8):
        M=complete_even(b)
        K=detect(differences(M))[0]
        out,trace=prepare(M,3,*K)
        assert 3 not in out and len(out)==1
        print("prior",b,K,trace)
    for g in (four,prism):
        trial(g,37)
    N,F,_=blow(*four(),[2]*6)
    M=menus(N,F)
    D=differences(M)
    log=[]
    K=detect(D,log=log)[0]
    assert log[-1][1]>len(F)
    print("two copies",log[-1],len(basis([1,2]+K)))
