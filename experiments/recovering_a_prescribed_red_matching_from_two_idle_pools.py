"""A two-pool test with no supplied slot origins, axes, graph or colours."""
from collections import Counter
from functools import reduce
from itertools import combinations
from math import gcd
from operator import xor

import networkx as nx

from reading_two_capacity_tests_on_the_same_hidden_slots import (
    acquire,choices,solver,spare,values)


def recover(M,target):
    """Normalize by shared spare labels, then by the common paired corner."""
    A=[spare(X) for X in M]
    if not A or not all(A):
        return
    D=[]
    for S in A:
        shifts={x^y for x in S for y in A[0]}
        ok=[d for d in shifts if sum(x^d in A[0] for x in S)>=3]
        if len(ok)!=1:
            return
        D.append(ok[0])
    corner=set.intersection(*[{v^d for v in X-S} for X,S,d in zip(M,A,D)])
    if len(corner)!=1:
        return
    anchor=corner.pop()
    D=[d^anchor for d in D]
    S=[frozenset(v^d for v in U) for U,d in zip(A,D)]
    if len(set(S))!=2:
        return
    red=S[0]
    blue=next(U for U in S if U!=red)
    if len(red&blue)<3:
        return
    Z=[{a^d for a in X-U} for X,U,d in zip(M,A,D)]
    if not all(len(Y)==4 and 0 in Y for Y in Z):
        return
    count=Counter(v for Y in Z for v in Y if v)
    E=[]
    for Y,U in zip(Z,S):
        pair=sorted(x for x in Y if count[x]>1)
        if len(pair)!=2:
            return
        a,b=pair
        if Y!={0,a,b,a^b}:
            return
        E.append((a,b,int(U==red)))
    V=sorted({x for x,n in count.items() if n>1})
    P=sorted(red|blue)
    if set(V)&set(P):
        return
    pre,rel=solver(V+P)
    if rel:
        return
    r=pre(reduce(xor,D,target))
    if r is None:
        return False
    if any(not (r>>j&1) for j in range(len(V))):
        return
    need={v for j,v in enumerate(P,len(V)) if r>>j&1}
    if len(V)+2*len(need)!=2*len(E):
        return
    G=nx.Graph([(a,b) for a,b,c in E])
    if len(G.edges)!=len(E) or not nx.is_bipartite(G):
        return
    lo=sum(c for a,b,c in E)-len(need&red)
    hi=lo+len(need&red&blue)

    def lift(J):
        out=[None]*len(E)
        for j in J:
            a,b,_=E[j]
            out[j]=a^b
        for x in sorted(need,key=lambda z:(z in red&blue,z)):
            j=next(j for j,U in enumerate(S) if out[j] is None and x in U)
            out[j]=x
        result=[a^d for a,d in zip(out,D)]
        assert all(x in Y for x,Y in zip(result,M))
        assert reduce(xor,result,0)==target
        return result

    return E,lo,hi,lift


def extremes(E,lo,hi,log):
    """Bounds plus the integer cycle lattice. A gap left inside gives outside."""
    G=nx.Graph()
    for j,(a,b,c) in enumerate(E):
        G.add_edge(a,b,index=j,weight=c)
    X=[]
    for method in [nx.min_weight_matching,nx.max_weight_matching]:
        J=method(G) if not X else method(G,maxcardinality=True)
        if 2*len(J)!=len(G):
            return "empty",None
        X.append((sum(G[u][v]["weight"] for u,v in J),sorted(G[u][v]["index"] for u,v in J)))
    (l,L),(h,H)=X
    pot={}
    side={}
    errors=[]
    for root in G:
        if root in pot:
            continue
        pot[root]=0
        side[root]=1
        part=[root]
        for u,v in nx.bfs_edges(G,root):
            pot[v]=G[u][v]["weight"]-pot[u]
            side[v]=-side[u]
            part.append(v)
        # The root potential can be shifted by half an integer. Kill one
        # odd circuit, keeping integral errors on every remaining edge.
        terms=[(G[u][v]["weight"]-pot[u]-pot[v],(side[u]+side[v])//2)
               for u,v in G.edges(part)]
        shift=next((a*b for a,b in terms if b),0)
        errors.extend(a-shift*b for a,b in terms)
    g=reduce(gcd,errors,0)
    log.append(("range",l,h,g))
    for z,J in X:
        if lo<=z<=hi:
            return "verified",J
    if not g or not any((j-l)%g==0 for j in range(max(lo,l),min(hi,h)+1)):
        return "empty",None
    return "outside",None


def select(M,y,engine=extremes):
    M=list(map(set,M))
    if not all(M):
        return "empty",None,[]
    R=recover(M,y)
    if R is False:
        return "empty",None,["span"]
    if R is None:
        return "outside",None,[]
    E,a,b,lift=R
    log=[("red",len(E),a,b)]
    st,J=engine(E,a,b,log)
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
    st,R,log=select(M,y,engine)
    if R is None:
        return st,None,log
    x=back(sum(X[a] for X,a in zip(M,R)))
    assert not values(F,x)
    W=expand(x)
    assert set(W)=={abs(l) for c in C for l in c}
    assert all(any(W[abs(a)]==int(a>0) for a in c) for c in C)
    return st,W,log
