"""Supply the cut and the boundary occurrence. Challenge the local promise."""
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from actual_signed_controls_after_all_dense_matching_edges_survive import chart
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,values,acquire)
from dense_marked_choices_on_long_alternating_routes import menus
from keeping_the_actual_matching_edge_across_every_tight_cut import (
    compute,factors,route)
from matching_two_parities_after_fixing_a_boundary_edge import (
    atom,outside,total)


def stretched(k):
    # Three paths of length 2k+1, even vertices versus odd vertices.
    E=[]
    for i in range(3):
        P=[0]+[2+2*k*i+(j^1) for j in range(2*k)]+[1]
        E.extend((a,b,i if a==0 else 0) for a,b in zip(P,P[1:]))
    return 6*k+2,E

def join(n,E,bip):
    J=[(i,n,0) for i in range(n) if not bip or i%2]
    K=[(i,n+1,0) for i in range(n) if not bip or not i%2]
    return n+2,E+J+K+[(n,n+1,0)]

def glue(n,E):
    u=n-2
    return n+4, [(a,b,0) for a in (u,n,n+1) for b in (n+2,n+3)]+[
             (a if a!=u else j,b if b!=u else j,c) for a,b,c in E
             for j in ((u,n,n+1) if u in (a,b) else (u,))]

def enums(n,E):
    def rec(U):
        if not U:
            yield frozenset()
            return
        a=min(U)
        for i,(x,y,c) in enumerate(E):
            if a in (x,y) and x in U and y in U:
                for W in rec(U-{x,y}):
                    yield W|{i}
    return list(rec(set(range(n))))

def count(W):
    # Simple graph, so two edges in each difference give a 4-cycle.
    U=set(W)
    groups=0
    while U:
        todo=[U.pop()]
        groups+=1
        while todo:
            A=todo.pop()
            V={B for B in U if len(A-B)==2}
            U-=V
            todo+=list(V)
    return groups


def all_cuts(n,E,W):
    # Canonical smaller encoding by excluding the last vertex.
    out=[]
    for x in range(1<<(n-1)):
        if not 3<=x.bit_count()<=n-3 or x.bit_count()%2==0:
            continue
        S={i for i,(a,b,c) in enumerate(E) if (x>>a^x>>b)&1}
        if all(len(J&S)==1 for J in W):
            out.append(S)
    return out


def witness(n,E,A):
    for c,J in A.items():
        assert sorted(v for j in J for v in E[j][:2])==list(range(n))
        assert total(E,J)==c


def check(n,E):
    W=enums(n,E)
    assert set().union(*W)==set(range(len(E)))
    return W,all_cuts(n,E,W)


def compare():
    for n,E in [(6,[(i,(i+1)%6,int(i==0)) for i in range(6)]),stretched(1)]:
        labels={total(E,J) for J in enums(n,E)}
        assert atom(n,E) is None
        # Deliberately call the positive-only search under a false assumption.
        raw=atom(n,E,certified=True)
        assert set(raw)!=labels and len(raw)==1
        print("miss",n,sorted(raw),sorted(labels))
        for b in (False,True):
            m,F=join(n,E,b)
            W,cuts=check(m,F)
            assert not cuts and count(W)==1
            root=atom(m,F)
            witness(m,F,root)
            assert set(root)==labels
            N,A=glue(m,F)
            T,cuts=check(N,A)
            assert count(T)==1
            ports={m-2,m,m+1,m+2,m+3}
            external={i for i,(u,v,c) in enumerate(A) if (u in ports)!=(v in ports)}
            assert external in cuts
            pin=next(i for i,(u,v,c) in enumerate(A) if (u,v)==(m-2,m-1))
            keep=[J for J in T if pin in J]
            assert count(keep)==len(labels)
            assert {total(A,J) for J in keep}==labels
            B=factors({j:(a,b) for j,(a,b,c) in enumerate(A)},None)
            orders=[len({v for e in H.values() for v in e}) for H in B]
            assert sorted(orders)==[6,m]
            tried=[route(B,A,i,atom,atom,None) for i in range(len(B))]
            assert (tried[orders.index(6)] is None and
                    set(tried[orders.index(m)])==labels)
            answer=compute(N,A,atom=atom)
            witness(N,A,answer)
            assert set(answer)==labels
            print("glue",n,b,len(W),len(T),len(cuts),len(keep),count(keep),
                  orders,[t is not None for t in tried])


def long_tests():
    for k in (1,2,5,8):
        n,E=stretched(k)
        m,F=join(n,E,True)
        r,V,_=outside(m,F,{n,1})
        assert atom(n,E) is None
        assert len(atom(n,E,certified=True))==1
        for order,rows in ((m,F),(r,V)):
            # Must not reach a bounded one-bit backend.
            table=atom(order,rows,cpm=None)
            assert set(table)=={0,1,2}
            witness(order,rows,table)
        print("long",k,m,len(F),r,len(V))


def small_tests():
    rng=Random(181)
    passed=refused=0
    for n in (0,2,4,6):
        P=list(combinations(range(n),2))
        for bits in range(1<<len(P)):
            E=[]
            for i,e in enumerate(P):
                if bits>>i&1:
                    E+=[(*e,rng.randrange(4)) for _ in range(1+int(rng.random()<.2))]
            A=atom(n,E)
            if A is None:
                refused+=1
                continue
            witness(n,E,A)
            assert set(A)=={total(E,J) for J in enums(n,E)}
            passed+=1
    assert (passed,refused)==(31170,1665)
    print("supports",passed,refused,flush=True)


def incidence(N,F,pin):
    M=menus(N,F)
    tag=4<<len(F)
    u,v,c=F[pin]
    j=M[u].index((4<<pin)^c)
    M[u][j]^=tag
    return M,tag

def signed(sign,hub):
    m,F=join(*stretched(1),True)
    N,A=glue(m,F)
    pin=next(i for i,(u,v,c) in enumerate(A) if {u,v}=={m-2,m-1 if hub else 1})
    labels={reduce(xor,(A[i][2] for i in J),0):J for J in enums(N,A) if pin in J}
    assert set(labels)=={0,1,2}
    # Compare the actual forced branch with an independent full enumeration.
    d,H,ids=outside(N,A,set(A[pin][:2]))
    table=atom(d,H)
    if hub:
        assert table is None
    else:
        assert set(table)==set(labels)
        labels={c:[pin]+[ids[i] for i in J] for c,J in table.items()}
    witness(N,A,labels)
    M,tag=incidence(N,A,pin)
    for target in (2,3):
        n,F,B,H,C,mark,P=chart(M,target^tag,sign)
        print('chart',hub,sign,target,N,len(A),n,len(C),flush=True)
        d,G,expand,gates,free=acquire(C)
        assert d==n and not free
        if target==2:
            e={v:i for i in labels[target] for v in A[i][:2]}
            k=x=0
            for j,T in enumerate(M):
                i=next(i for i,a in enumerate(T) if ((a&~tag)>>2)==1<<e[j])
                if i:
                    x|=1<<(k+i-1)
                k+=len(T)-1
            assert k==n and not values(F,x)
            u=0
            for j in reversed(range(n)):
                assert (1<<j) in B[j]
                u|=(((x>>j)^int(0 in B[j])^
                     sum(u>>(t.bit_length()-1) for t in B[j] if t))&1)<<j
            assert values(B,u)==x and not values(H,u)
        key={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(P)}
        v=sum(key[a]<<i for i,a in enumerate(sorted(key)))
        raw=expand(v)
        assert lift(P,raw)==u
        loss=score(C,raw)
        print('loss',target,x,u,loss,flush=True)
        if target==2:
            assert not loss and not values(G,v)
            sel=Selector(raw,C,sign)
            assert sel.variables[2*len(raw)+1]==sign
            if not hub:
                probe(Field(sel.Q),sel)
        else:
            assert values(F,x) and values(H,u) and loss
    return sign


if __name__=="__main__":
    compare()
    long_tests()
    small_tests()
    controls()
    for sign in (0,1):
        signed(sign,True)
    calls(packet(),[signed(s,False) for s in (0,1)])
