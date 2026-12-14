"""Turn kernel signatures of menu occurrences into a marked matching.

Every recovered incidence pair is a public consequence on the affine
relaxation. Keep independent supplementary equations and their target.
"""
from collections import defaultdict
from functools import reduce
from itertools import combinations
from operator import xor

from keeping_the_actual_matching_edge_across_every_tight_cut import (
    compute,neighbors,parts)
from listing_dense_vertex_rows_by_packing_public_columns import bits,solver


def pair_graph(M,y,log):
    n=len(M)
    V=[(j,x) for j,T in enumerate(M) for x in sorted(T)]
    W=[(x<<n)|(1<<j) for j,x in V]
    pre,ker=solver(W)
    z=pre((y<<n)|((1<<n)-1))
    if z is None:
        return False
    A=defaultdict(list)
    for i in range(len(V)):
        f=sum(((c>>i)&1)<<k for k,c in enumerate(ker))
        A[f,(z>>i)&1].append(i)
    F={}
    parent={}
    for key,L in A.items():
        if len(L)%2:
            return
        # Pair smaller arities to larger ones in tied classes.
        L.sort(key=lambda i:len(M[V[i][0]]))
        t=len(L)//2
        for a,b in zip(L[:t],L[t:]):
            j=len(F)
            parent[j]=key
            F[j]=(a,b)

    def ends(j):
        a,b=F[j]
        return V[a][0],V[b][0]
    for switches in range(n):
        G=neighbors({j:ends(j) for j in F})
        if len(G)<n:
            return
        C=list(parts(G,range(n)))
        if len(C)==1:
            break
        block={v:i for i,X in enumerate(C) for v in X}
        seen={}
        for j in F:
            sig=parent[j]
            if not sig[0]:
                continue
            i=seen.setdefault(sig,j)
            if block[ends(i)[0]]!=block[ends(j)[0]]:
                a,b=F[i]
                c,d=F[j]
                F[i],F[j]=(a,c),(b,d)
                break
        else:
            return
    else:
        return

    rows=[0]*n
    code={}
    for a,(j,x) in enumerate(V):
        rows[j]|=1<<a
        for k in bits(x):
            code[k]=code.get(k,0)|(1<<a)
    rows.extend((1<<a)|(1<<b) for a,b in F.values())
    base=len(rows)
    rows.extend(code.values())
    _,rel=solver(rows)
    skip={w.bit_length()-1 for w in rel}
    extra=[r for i,r in enumerate(rows) if i>=base and i not in skip]
    if len(extra)>2:
        return
    def mark(w):
        return sum(((r&w).bit_count()%2)<<i for i,r in enumerate(extra))
    labels=[]
    pairs=[]
    E=[]
    for j,(a,b) in F.items():
        u,v=ends(j)
        if u==v:
            continue
        pairs.append((V[a],V[b]))
        E.append((u,v,mark((1<<a)|(1<<b))))
        labels.append((u,v,V[a][1],V[b][1]))
    log.append(("signature",n,len(V),len(ker),len(A),switches,len(extra)))
    return E,pairs,labels,mark(z)


def read(M,y,*,engine=compute,log=None):
    if log is None:
        log=[]
    if any(not T for T in M):
        return "empty",None
    data=pair_graph(M,y,log)
    if data is None:
        return "outside",None
    if data is False:
        return "empty",None
    E,P,_,need=data
    R=engine(len(M),E,log=log)
    if R is None:
        return "outside",None
    if need not in R:
        return "empty",None
    x=[None]*len(M)
    for j in R[need]:
        for v,c in P[j]:
            assert x[v] is None
            x[v]=c
    assert all(a in T for a,T in zip(x,M)) and reduce(xor,x,0)==y
    return "verified",x


def links(k,size=6):
    """Cycle with a direct and an alternative connection at each link."""
    assert k>=3 and size>=6 and size%2==0
    m=2*k
    E=[]
    for i in range(m):
        j=(i+1)%m
        u=m+size*i
        E.extend([(i,j,0),(i,u,1+i%2),(u+1,j,0)])
        E.extend((u+a,u+b,0) for a,b in combinations(range(size),2)
                 if (a,b)!=(0,1))
    return (size+1)*m,E
