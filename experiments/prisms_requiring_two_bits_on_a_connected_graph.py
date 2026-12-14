"""Controls for the public short-row algorithm. Hidden chart used for audits."""
from functools import lru_cache
from itertools import combinations
from random import Random

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from nonrooted_choices_on_faces_and_cubic_graphs import cubic,printed
from reading_short_rows_on_a_connected_two_mark_graph import (
    acquire,basis,bits,read,residual,short_words,solve,values)


def marked(t,short=False):
    assert t>=10
    M=[[x<<2 for x in X] for X in cubic(t)[0]]
    z=[1,1,2,2] if short else [1,1,2,2,3]
    for j,a in enumerate(z):
        i=t+2*j
        k=M[i].index(4<<i)
        M[i][k]^=a
    return M


def target(t):
    ring=(1<<t)-1
    return 4*(ring|(ring<<(2*t)))


def exact(n,E):
    """Same small matching DP, branching at the lowest remaining degree."""
    if n>64:
        return
    G=[[] for _ in range(n)]
    for j,(u,v,c) in enumerate(E):
        G[u].append((v,c,j))
        G[v].append((u,c,j))
    @lru_cache(None)
    def visit(S):
        if not S:
            return {0:()}
        i=min(bits(S),key=lambda i:sum((S>>j)&1 for j,c,e in G[i]))
        result={}
        for j,c,e in G[i]:
            if S>>j&1:
                for t,W in visit(S^(1<<i)^(1<<j)).items():
                    result[t^c]=(e,)+W
        return result
    return visit((1<<n)-1)


def profile(t,short):
    D=sorted({a^b for X in marked(t,short) for a,b in combinations(X,2)})
    W=short_words(D,4)
    P=residual(D,basis(W))
    assert len(D)==6*t and len(basis(D))==3*t+1
    assert min(w.bit_count() for w in W)==4
    assert len(P)==(0 if short else 2)
    assert all(p<4 for p in P)
    print("weight four",t,short,len(D),len(W),len(P),flush=True)


def signed(t,short,s):
    M=marked(t,short)
    for pin in (0,1):
        n,F,H,(C,mark,P)=printed(M,target(t)^pin,s)
        status,W,log=read(C,backend=exact)
        if not pin:
            assert status=="verified" and not score(C,W)
            u=lift(P,W)
            x=undo(n,u)
            assert not values(H,u) and not values(F,x)
            old=C,W
            loss=0
        else:
            assert status=="empty" and W is None and values(F,x) and values(H,u)
            d,G,expand,_,free=acquire(C)
            assert d==n and not free
            primary={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(P)}
            v=sum(primary[a]<<i for i,a in enumerate(sorted(primary)))
            bad=expand(v)
            loss=score(C,bad)
            assert loss and lift(P,bad)==u and values(G,v)
        assert log[1][0]==("support" if short else "project")
        print("signed",t,short,s,pin,n,len(C),status,x,u,loss,log[0],log[1],flush=True)
    if t==10 and not short:
        C,W=old
        sel=Selector(W,C,s)
        i=2*len(W)
        assert sel.variables[i:i+2]==bytes((1-s,s))
        probe(Field(sel.Q),sel)
        return sel.variables[i+1]


if __name__=="__main__":
    controls()
    last=[]
    for short in (False,True):
        for t in (10,11,12,14,20,32):
            profile(t,short)
        for t in (10,12):
            for s in (0,1):
                hit=signed(t,short,s)
                if hit is not None:
                    last.append(hit)
    calls(packet(),last)
