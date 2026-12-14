"""Compare subcubic and four-regular projected edges before and after printing."""
from collections import Counter
from functools import partial,reduce
from itertools import combinations,product
from operator import xor
from random import Random

import networkx as nx

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from deleting_collision_buckets_in_a_subcubic_graphic_quotient import (
    degree_three,triangles)
from forcing_matching_marks_with_an_odd_ring_after_removing_periods import build,four
from matching_nonrooted_menus_by_their_graphic_differences import moving
from nonrooted_choices_on_faces_and_cubic_graphs import printed
from reading_short_rows_on_a_connected_two_mark_graph import (
    acquire,basis,choices,read,residual,short_words,solve,values)
from retaining_both_marks_on_projected_choice_menus import known
from transferring_single_bit_answers_between_matching_components import bounded,sample


def columns(M):
    return sorted({a^b for T in M for a,b in combinations(T,2)})


def degree(M):
    D={x>>2 for x in columns(M)}-{0}
    assert all(x.bit_count()==2 for x in D)
    return len(D),Counter(sum(d>>i&1 for d in D) for i in range(max(D).bit_length())
                          if any(d>>i&1 for d in D))


def first():
    for ring,steps,final in ((False,12,(12,{4:6})),(True,0,(84,{4:42}))):
        M,t,_,_=build(*four(),3,ring)
        M=list(map(set,M))
        before=degree(M)
        count=0
        while (hit:=moving(M)):
            _,a=hit
            M=[{min(m,m^a) for m in T} for T in M]
            t=min(t,t^a)
            count+=1
        assert count==steps and degree(M)==final and t&3==3
        print("periods",ring,before,count,degree(M))
    log=solve(triangles(3),2,d=3,pair=degree_three)[2]
    assert log[0]==("rank",25,10,0,10)
    print("short",log[0])
    rng=Random(43)
    for i in range(100):
        T=[set(rng.sample(range(4,8),rng.randrange(1,4)))|{0} for j in range(4)]
        T.append({0,4,8,16})
        w={reduce(xor,row,0) for row in product(*T)}
        for y in range(32):
            st,x,l=degree_three(T,y,1,2)
            assert st==("verified" if y in w else "empty"),(T,y,l,w)
    print("literal",32*(i+1))


def larger():
    for G in ([nx.circular_ladder_graph(k) for k in (3,5,10,16)]
              +[nx.complete_bipartite_graph(4,4),nx.cycle_graph(6),
                nx.disjoint_union(nx.cycle_graph(4),nx.complete_graph(4))]):
        old=[(x,y,i if x==0 and i<3 else 0) for i,(x,y) in enumerate(G.edges)]
        M,t,E,decode=build(len(G),old)
        H=nx.Graph((x,y) for x,y,_ in E)
        assert nx.is_connected(H) and not list(nx.bridges(H))
        assert H.size()==len(E) and all(d==3 for _,d in H.degree)
        assert not moving(list(map(set,M)))
        D=columns(M)
        L=basis(short_words(D,4))
        assert len(D)==3*len(M) and len(L)==len(E)-1 and len(basis(D))==len(E)+1
        assert sorted(basis(residual(D,L))) in ([1,2],[1,3],[2,3])
        assert degree(M)==(len(D),{4:len(E)})
        # A perfect matching in the base and one orientation on the ring.
        B=H.subgraph(range(len(M)-(t>>2).bit_count()))
        mates={v:w for a,b in nx.max_weight_matching(B,maxcardinality=True)
               for v,w in ((a,b),(b,a))}
        assert len(mates)==len(B)
        x=[None]*len(M)
        for j,(v,w,c) in enumerate(E):
            if v>=len(B):
                x[v]=4<<j
            elif mates[v]==w:
                x[v]=(4<<j)^c
                x[w]=4<<j
        y=reduce(xor,x,0)^t
        assert y in range(4)
        result=build(len(G),old,y)[3](x)
        print("growing",len(G),len(M),len(D),len(L),y,len(result))


def signed():
    forced=[]
    exact=partial(bounded,cap=52)
    for d,y in product((6,4),range(4)):
        if d==4:
            M,t,E,decode=build(*four(),y)
            expected=("rank",84,43,41,2)
            st,x,_=known(M,t,1,2,backend=partial(sample,rng=Random(37)))
            assert st==("verified" if y<3 else "outside")
            if x is not None:
                decode(x)
        else:
            M,t=triangles(6),y
            assert degree(M)==(24,{2:6,3:12})
            expected=("rank",49,19,17,2)
        options=dict(d=d,backend=exact,pair=degree_three if d==6 else known)
        st,x,L=solve(M,t,**options)
        assert L[0]==expected and st==("verified" if y<3 else "empty")
        if d==4 and x is not None:
            decode(x)
        for s in range(2):
            n,F,H,(C,mark,P)=printed(M,t,s)
            m,G,expand,_,free=acquire(C)
            assert m==n and not free
            T,want,back=choices(m,G)
            assert moving(list(map(set,T))) is None
            assert sorted(map(len,T))==sorted(map(len,M))
            status,W,log=read(C,**options)
            assert status==st and log[0]==expected
            if d==6 and y>=2:
                assert log[1][-1][-1]==("ranks",[2]*6)
                assert all(a[-1]=="empty" for a in log[1][-1][:-1])
            print("signed",d,y,s,n,len(C),status,log[:2],flush=True)
            if W is None:
                continue
            u=lift(P,W)
            old=undo(n,u)
            assert not score(C,W) and not values(H,u) and not values(F,old)
            x=[]
            k=0
            for B in M:
                a=(old>>k)&((1<<(len(B)-1))-1)
                assert a.bit_count()<=1
                x.append(B[a.bit_length()])
                k+=len(B)-1
            assert k==n and reduce(xor,x,0)==t
            if d==4:
                decode(x)
            elif y==2:
                sel=Selector(W,C,s)
                assert sel.variables[2*len(W)+1]==s
                probe(Field(sel.Q),sel)
                forced.append(s)
    assert forced==[0,1]
    return forced


if __name__=="__main__":
    controls()
    first()
    larger()
    calls(packet(),signed())
