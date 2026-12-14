"""Independent sum certificates on the supplied dense choice examples."""
from collections import Counter
from functools import reduce
from itertools import combinations,product
from operator import xor
from random import Random

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from choosing_both_marks_after_conditioning_on_a_tight_cut import prepare as cuts
from dense_marked_choices_on_long_alternating_routes import (
    complete_even,fano,parallel,plane,rails,simple)
from listing_dense_vertex_rows_by_packing_public_columns import detect,differences
from nonrooted_choices_on_faces_and_cubic_graphs import printed
from reading_short_rows_on_a_connected_two_mark_graph import acquire,choices,values
from spanning_dense_menu_differences_before_finding_the_projection import prepare


def translated(M):
    rng=Random(37)
    r=max(x for A in M for x in A).bit_length()
    L=[(1<<i)^rng.getrandbits(i) for i in range(r)]
    R=[((1<<i)|(rng.getrandbits(r-i)<<i)) for i in range(r)]
    def mul(X,v):
        s=0
        while v:
            s^=X[(v&-v).bit_length()-1]
            v&=v-1
        return s
    def mix(x):
        return mul(R,mul(L,x))
    Z=[]
    t=0
    for A in M:
        a=rng.getrandbits(r)
        t^=a
        Z.append({mix(x)^a for x in A})
    rng.shuffle(Z)
    return Z,[mix(x)^t for x in range(4)],[mix(1),mix(2)]


def bounded_routes(length):
    n,E=rails(length)
    C=[[4<<(3*i+j) for j in range(3)] for i in range(n)]
    M=C[:]
    for u,v,c in E:
        M.extend([a,b^c,C[u][(j+1)%3]]
                 for j,a in enumerate(C[u]) for b in C[v])
    return M


def direct():
    M=fano([range(7)])
    assert prepare(M)[0] is None
    result=Counter(reduce(xor,x,0) for x in product(*M))
    assert len(result)==256 and min(result.values())==4 and max(result.values())==13
    L,log=prepare(M,limit=256)
    assert all((L(y) is not None)==bool(result[y])==bool((y>>2).bit_count()%2)
               for y in range(512))
    print("fano",log,len(result),min(result.values()),max(result.values()))
    for A in (plane(),bounded_routes(1),bounded_routes(3)):
        S,log=prepare(A)
        assert log[-1]==("quotient",0,0,1)
        print("direct",len(A),log)
        M,y,P=translated(A)
        S,log=prepare(M)
        assert S is not None and log[-1]==("quotient",0,0,1)
        actual=reduce(xor,map(min,M),0)
        assert all(S(actual^b^y[0]) is not None for b in y)
        print("mixed",len(A),log)
    for h in (2,4,6,8):
        A=[[x&~3 for x in T] for T in plane()]
        for j in range(h//2):
            A[j][1]^=1<<(2*j+52)
            A[j][2]^=1<<(2*j+53)
        S,log=prepare(A)
        assert log[-1]==("quotient",h//2,h,3**(h//2))
        assert all((S(b<<52) is not None)==all((b>>i)&3!=3 for i in range(0,h,2))
                   for b in range(1<<h))
        print("concentrated",h,log)
    rng=Random(41)
    for j in range(320):
        T=[set(rng.sample(range(32),rng.randrange(5))) for _ in range(rng.randrange(6))]
        L,log=prepare(T,limit=32)
        W={reduce(xor,X,0) for X in product(*T)}
        assert all((L(y) is not None)==(y in W) for y in range(32))
    print("literal",32*(j+1))


def matching():
    for M in (simple(1,2),simple(1,3),parallel(2,3),complete_even(6),complete_even(8)):
        for Z,t,P in ((M,list(range(4)),[1,2]),translated(M)):
            W,log=cuts(Z,t[0],*P)
            assert W is not None and set(W)==set(t[:3])
            print("cuts",len(M),P==[1,2],log,flush=True)
    for m in (6,8):
        M=complete_even(m)
        U,_,_=detect(differences(M))
        for y in range(4):
            W,log=cuts(M,y,*U)
            assert W is not None and (y in W)==(y!=3)
            print("received",m,y,U,log,sorted(W))


def signed():
    forced=[]
    for m in (0,6,8):
        B=complete_even(m) if m else fano([range(7)])
        for v,s in product(range(4),range(2)):
            y=v^(0 if m else 4)
            n,F,H,(C,mark,P)=printed(B,y,s)
            d,G,expand,_,free=acquire(C)
            assert n==d and not free
            M,u,back=choices(d,G)
            if m:
                U,_,_=detect(differences(M))
                W,log=cuts(M,u,*U)
                assert W is not None
                z=W.get(u)
                info=(U,u,sorted(W))
            else:
                table,log=prepare(M,limit=256)
                z=table(u)
                info=()
            assert (z is None)==(m!=0 and v==3)
            print("signed",m,v,s,len(C),z is not None,log,info,flush=True)
            if z is None:
                continue
            x=back(sum(A[a] for A,a in zip(M,z)))
            assert not values(G,x)
            raw=expand(x)
            w=lift(P,raw)
            original=undo(n,w)
            assert not score(C,raw) and not values(H,w) and not values(F,original)
            bits=0
            total=0
            for A in B:
                code=(original>>bits)&((1<<(len(A)-1))-1)
                assert code.bit_count()<=1
                total^=A[code.bit_length()]
                bits+=len(A)-1
            assert total==y and bits==n
            if not m and v==3:
                sel=Selector(raw,C,s)
                assert sel.variables[2*len(raw)+1]==s
                probe(Field(sel.Q),sel)
                forced.append(s)
    assert forced==[0,1]
    return forced


if __name__=="__main__":
    controls()
    direct()
    matching()
    calls(packet(),signed())
