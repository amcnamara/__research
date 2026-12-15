"""General Exact Matching. Two slots per edge, no supplied pairing of slots."""
from collections import Counter,defaultdict
from functools import reduce
from operator import xor

from encoding_two_idle_counts_on_a_hidden_bipartite_graph import encode,rows
from recovering_a_prescribed_red_matching_from_two_idle_pools import (
    acquire,choices,extremes,solver,spare,values)


def paired(n,E,low=0,high=None):
    """Build pools long enough for all requested counts in [low,high]."""
    if high is None:
        high=n//2
    assert 0<=low<=high<=n//2 and n%2==0
    cut=n+1+2*len(E)
    shared=[1<<(cut+i) for i in range(3)]
    pools=[]
    cut+=3
    for c,used in enumerate([n-2*high,2*low]):
        size=2*sum(b==c for u,v,b in E)-used
        assert size>=0
        pools.append([1<<(cut+i) for i in range(size)])
        cut+=size
    M=[]
    for j,(a,b,c) in enumerate(E):
        for u in (a,b):
            M.append(shared+pools[c]+[(1<<v)|(1<<(n+1+2*j+i))
                                      for v in (u,n) for i in (0,1)])
    def demand(k):
        assert low<=k<=high
        return ((1<<n)-1)|sum(pools[0][2*(high-k):]+pools[1][2*(k-low):])
    return M,demand


def signed(M,y,sign):
    """A fixed leading guard protects the length of every signed XOR chain."""
    n,F=rows(M,y)
    assert all(len(X)>=7 for X in M) and len(F[0])>=4
    H=F[:1]+[f^F[0] for f in F[1:]]
    return n,F,encode(n,H,sign,14,preserve=True,with_primary=True)


def recover(M,y):
    A=[spare(X) for X in M]
    if not A or not all(len(U)>=3 for U in A):
        return
    D=[]
    for U in A:
        shifts={a^b for a in A[0] for b in U}
        ok=[d for d in shifts if sum(a^d in A[0] for a in U)>=3]
        if len(ok)!=1:
            return
        D.append(ok[0])
    common=set.intersection(*[{x^d for x in U} for U,d in zip(A,D)])
    if len(common)<3:
        return
    D=[d^min(common) for d in D]
    S=[frozenset(x^d for x in U) for U,d in zip(A,D)]
    if len(set(S))!=2:
        return
    red=S[0]
    P=sorted(set.union(*map(set,S))-{0})
    R=[{x^d for x in X-U} for X,U,d in zip(M,A,D)]
    if not all(len(T)==4 for T in R):
        return
    C=Counter(x for T in R for x in T)
    bags=defaultdict(list)
    options=[]
    for j,T in enumerate(R):
        B=frozenset(x for x in T if C[x]==2)
        if len(B)!=2:
            return
        bags[B].append(j)
        options.append({min(B)^x for x in T-B})
    support=Counter(x for T in options for x in T)
    V=[]
    for T,U in zip(options,R):
        good=[x for x in T if support[x]>=2]
        if len(good)!=1:
            return
        V.append(good[0])
    E=[]
    ids=[]
    for B,J in bags.items():
        if len(J)!=2:
            return
        u,v=J
        if S[u]!=S[v] or V[u]==V[v]:
            return
        for i in J:
            if R[i]!=B|{x^V[i] for x in B}:
                return
        E.append((V[u],V[v],int(S[u]==red)))
        ids.append((u,v,min(B)))
    Z=sorted(set(V))
    if len({frozenset((a,b)) for a,b,c in E})!=len(E) or len(Z)%2:
        return
    B=[x for bag in bags for x in bag]
    pre,rel=solver(Z+B+P)
    if rel:
        return
    r=pre(reduce(xor,D,y))
    if r is None:
        return False
    if r% (1<<(len(Z)+len(B))) != (1<<len(Z))-1:
        return
    need={z for j,z in enumerate(P,len(Z)+len(B)) if r>>j&1}
    if len(Z)+len(need)!=len(M):
        return
    blue=next(U for U in S if U!=red)
    a=2*sum(c for u,v,c in E)-len(need&red)
    b=a+len(need&red&blue)

    def lift(J):
        out=[None]*len(M)
        for j in J:
            u,v,x=ids[j]
            out[u],out[v]=V[u]^x,V[v]^x
        for x in sorted(need,key=lambda z:(z in red&blue,z)):
            i=next(i for i,U in enumerate(S) if out[i] is None and x in U)
            out[i]=x
        Q=[x^d for x,d in zip(out,D)]
        assert all(x in U for x,U in zip(Q,M)) and reduce(xor,Q,0)==y
        return Q

    return E,(a+1)//2,b//2,lift


def select(M,y,engine=extremes):
    R=recover(list(map(set,M)),y)
    if R is False:
        return "empty",None,["span"]
    if R is None:
        return "outside",None,[]
    E,lo,hi,lift=R
    log=[("paired",len(E),lo,hi)]
    st,J=engine(E,lo,hi,log)
    return st,None if J is None else lift(J),log


def read(C,engine=extremes):
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in C):
        return "outside",None,[]
    P=acquire(C)
    if not P:
        return "outside",None,[]
    n,F,expand,_,_=P
    T=choices(n,F)
    if T is None:
        return "outside",None,[]
    M,y,back=T
    if back is None:
        return "empty",None,["local"]
    st,Q,log=select(M,y,engine)
    if Q is None:
        return st,None,log
    x=back(sum(U[a] for U,a in zip(M,Q)))
    assert not values(F,x)
    W=expand(x)
    assert set(W)=={abs(l) for c in C for l in c}
    assert all(any(W[abs(a)]==int(a>0) for a in c) for c in C)
    return st,W,log
