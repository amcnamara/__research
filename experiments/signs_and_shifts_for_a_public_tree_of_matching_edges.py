"""Whole signed input -> localized words -> attained parities and actual IDs."""
from collections import Counter
from functools import reduce
from itertools import product
from operator import xor
from random import Random

from actual_signed_controls_after_all_dense_matching_edges_survive import (
    Field,Selector,acquire,calls,chart,controls,fast,lift,packet,probe,score,values)
from choosing_both_marks_after_conditioning_on_a_tight_cut import (
    prepare,totals)
from collapsing_recovered_choice_groups_after_the_two_cut_checks import groups
from listing_dense_vertex_rows_by_packing_public_columns import basis
from matching_two_parities_after_fixing_a_boundary_edge import atom
from recovering_matched_occurrences_from_their_affine_signatures import (
    compute,links,pair_graph,read)
from regular_choices_with_all_matching_edges_live import menus
from retaining_both_marks_on_projected_choice_menus import bounded
from separating_the_marked_vertices_inside_a_dense_matching_test import shear


def plane(n,occ):
    adj=[[] for i in range(n)]
    for i,j,x,y in occ:
        adj[i].append((j,x^y))
        adj[j].append((i,x^y))
    pot={0:0}
    todo=[0]
    for u in todo:
        for v,a in adj[u]:
            if v not in pot:
                pot[v]=pot[u]^a
                todo.append(v)
    return basis(pot[i]^pot[j]^x^y for i,j,x,y in occ)


def local_engine(n,E,log):
    return compute(n,E,atom=atom,log=log)


def previous(M,t,cmr):
    n=len(M)
    log=[]
    E,P,L,c=pair_graph(M,t,log)
    out,trial=totals(n,L)
    assert out is None and groups(n,L) is None and bounded(n,E) is None
    if cmr:
        K=plane(n,L)
        assert len(K)==2
        old,trace=prepare(M,t,*K)
        assert old is None
    else:
        trace=[]
    print("previous",log[0],trial[0],trace,flush=True)
    return E,P


def summary(log):
    return sorted(Counter(x[0] for x in log).items()),sorted(
        Counter(x[1] for x in log if x[0]=="call").items())


def signed(k,s,sign):
    m,E=links(k,s)
    M=menus(m,E)
    for t in (2,3):
        n,F,B,H,C,mark,P=chart(M,t,sign)
        d,G,expand,gates,free=acquire(C)
        assert d==n and not free
        T,y=fast(n,G)
        V=[set(Z) for Z in T]
        previous(V,y,True)
        log=[]
        status,word=read(V,y,engine=local_engine,log=log)
        if t==2:
            assert status=="verified"
            v=sum(U[c] for U,c in zip(T,word))
            W=expand(v)
            u=lift(P,W)
            x=values(B,u)
            assert not score(C,W) and not values(F,x) and not values(H,u)
            if k==3:
                sel=Selector(W,C,sign)
                j=2*len(W)
                assert sel.variables[j:j+2]==bytes((1-sign,sign))
                probe(Field(sel.Q),sel)
                last=sel.variables[j+1]
            else:
                last=None
            loss=0
        else:
            assert status=="empty" and word is None and values(F,x) and values(H,u)
            key={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(P)}
            old=sum(key[a]<<i for i,a in enumerate(sorted(key)))
            bad=expand(old)
            loss=score(C,bad)
            assert lift(P,bad)==u and loss
        print("signed",k,s,sign,t,status,n,len(C),gates,loss,summary(log),x,flush=True)
    return last


def general():
    # No connected drawing supplied. The initial pairs split into cycles.
    for n in (8,18,40):
        A=menus(n,[(i,(i+1)%n,0) for i in range(n)])
        log=[]
        assert read(A,0,log=log)[0]=="verified"
        assert log[0][-2]==n//2-1
        print("switches",log[0])
    rng=Random(482)
    C=Counter()
    for _ in range(310):
        M=[set(rng.sample(range(8),rng.randrange(2,5))) for i in range(rng.randrange(2,6))]
        W={reduce(xor,J,0) for J in product(*M)}
        for t in range(8):
            st,Z=read(M,t)
            C[st]+=1
            if st!="outside":
                assert (st=="verified")== (t in W)
    print("unpromised",sorted(C.items()),flush=True)


def shifted(k,s):
    n,E=links(k,s)
    P,shift,_=shear(menus(n,E),37)
    M=[set(T) for T in P]
    F,Y=previous(M,shift(3),s<10)
    log=[]
    R=local_engine(n,F,log)
    W={reduce(xor,(a for j in J for i,a in Y[j]),0) for J in R.values()}
    assert W=={shift(i) for i in (0,1,2)}
    print("shifted",k,s,n,len(E),len(W),summary(log),flush=True)


if __name__=="__main__":
    general()
    for k,s in [(3,6),(5,8),(10,6),(3,22)]:
        shifted(k,s)
    controls()
    last=[signed(3,6,s) for s in (0,1)]
    for sign in (0,1):
        signed(5,8,sign)
    calls(packet(),last)
