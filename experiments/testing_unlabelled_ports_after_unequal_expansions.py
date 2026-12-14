"""Unlabelled differences on the actual irregular and incomplete blocks."""
from functools import reduce
from operator import xor

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score)
from choosing_a_parity_branch_on_mixed_pigeonhole_guards import encode
from choosing_between_two_unpaired_external_ports import solve as two
from dense_marked_choices_on_long_alternating_routes import menus,rails,simple
from forcing_matching_marks_with_an_odd_ring_after_removing_periods import four
from listing_dense_vertex_rows_by_packing_public_columns import differences,detect
from nonrooted_choices_on_faces_and_cubic_graphs import rows
from reading_short_rows_on_a_connected_two_mark_graph import (
    acquire,choices,realize,values)
from recovering_incident_options_from_four_distinct_menus import (
    basis,choose,from_chart,incidence,reconstruct)
from regular_choices_with_all_matching_edges_live import blow,literal
from separating_the_marked_vertices_inside_a_dense_matching_test import prism
from testing_recovered_marks_on_dense_triangles_and_tight_cuts import translated


def irregular(l=1,kind=0):
    n,E=rails(l)
    links=[(u,v,c) for j,(u,v,c) in enumerate(E) for _ in range(3+int(j==0))]
    d=[0]*n
    for u,v,c in links:
        d[u]+=1
        d[v]+=1
    root=[]
    F=[]
    size=0
    for v,k in enumerate(d):
        root.append(size)
        defect=1+(v%3) if kind==2 or kind==1 and v==0 else 0
        F.extend((size+i,size+k+j,defect if (i,j)==(1,2) else 0)
                 for i in range(k) for j in range(k-1))
        size+=2*k-1
    for u,v,c in links:
        F.append((root[u],root[v],c))
        root[u]+=1
        root[v]+=1
    return menus(size,F)


def short(d=5):
    E=[]
    for k in range(2):
        b=(2*d-1)*k
        E+=[(b+i,b+d+j,1 if (i,j)==(1,2) else 0) for i in range(d) for j in range(d-1)]
    E+=[(i,i+(2*d-1),0) for i in range(d)]
    return menus(2*(2*d-1),E)


def four_totals(name,M,t,P,allowed=3):
    R=reconstruct(M)
    G,sites,bundles,shift=R[0]
    parity,K=incidence(G)
    assert len(K)==2 and len(basis(K+P))==2
    for i,y in enumerate(t):
        st,z,log=from_chart(M,y,R)
        assert parity(y)==0
        assert st==("verified" if i<allowed else "empty")
        if z is not None:
            assert all(x in A for x,A in zip(z,M)) and reduce(xor,z,0)==y
    print(name,len(M),allowed,log,flush=True)


def controls_on_menus():
    assert choose(simple(1,1),2)[0]=="outside"
    for M,t in ((simple(1,2),range(4)),translated(simple(1,2))[:2]):
        assert choose(M,t[0])[0]=="outside"
        for i,y in enumerate(t):
            st,z,log=two(M,y)
            assert st==("verified" if i<3 else "empty")
            print("two",i,log)
    four_totals("simple",simple(1,3),range(4),[1,2])
    for g in (four,prism):
        n,E=g()
        N,F,_=blow(n,E,[2]*len(E))
        M,t,P=translated(menus(N,F))
        exact=literal(n,E)
        for i,y in enumerate(t):
            st,z,log=two(M,y)
            assert st==("verified" if i in exact else "empty")
            print("twice",n,i,log)
    N,E,_=blow(*four(),[3]*6)
    assert (N,len(E))==(84,378)
    four_totals("path",*translated(menus(N,E)))
    for j in range(3):
        M,t,P=translated(irregular(1,j))
        D=differences(M)
        assert (len(M),len(D),len(basis(D)))==(242,9054,1109)
        assert detect(D) is None
        if j<2:
            assert realize(D,True) is None
            proj=sorted({min(x,x^P[0],x^P[1],x^P[0]^P[1]) for x in D})
            assert realize(proj,True) is not None
        four_totals("irregular",M,t,P,4 if j else 3)


def signed():
    forced=[]
    M=short()
    for y in (1,1^(4*((1<<20)-1))):
        n,F=rows(M,y)
        for s in (0,1):
            C,mark,P=encode(n,[f.copy() for f in F],s,14,with_primary=True)
            d,G,expand,_,free=acquire(C)
            T,u,back=choices(d,G)
            st,z,log=choose(T,u)
            assert st==("verified" if y==1 else "empty")
            print("signed",n,d,y,s,len(C),st,log,flush=True)
            if z is None:
                continue
            x=back(sum(A[a] for A,a in zip(T,z)))
            assert not values(G,x)
            raw=expand(x)
            original=lift(P,raw)
            assert not score(C,raw) and not values(F,original)
            bits=0
            total=0
            for A in M:
                code=(original>>bits)&((1<<(len(A)-1))-1)
                assert code.bit_count()<=1
                total^=A[code.bit_length()]
                bits+=len(A)-1
            assert total==y and bits==n
            sel=Selector(raw,C,s)
            assert sel.variables[2*len(raw)+1]==s
            probe(Field(sel.Q),sel)
            forced.append(s)
    assert forced==[0,1]
    return forced


if __name__=="__main__":
    controls()
    calls(packet(),signed())
    controls_on_menus()
