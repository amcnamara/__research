"""Pair repeated differences only after the internal origins have aligned.

For two copies one cannot infer the true matching of the endpoints from
their equal difference. Test the two possible affine readings independently
for each edge. The public target then fixes a bit at each bundle.
"""
from itertools import combinations
from functools import reduce
from operator import xor

from recovering_incident_options_from_four_distinct_menus import (
    alignment,inside,solver,totals)


def dual(M,y):
    B=list(map(min,M))
    labels=[(i,x) for i,T in enumerate(M) for x in T if x!=B[i]]
    pre,null=solver([x^B[i] for i,x in labels])
    coord=pre(reduce(xor,B,y))
    if coord is None:
        return

    def read(S):
        mask=sum(1<<j for j,(i,x) in enumerate(labels)
                 if ((i,x) in S)!=((i,B[i]) in S))
        if any((mask&v).bit_count()%2 for v in null):
            return
        return ((coord&mask).bit_count()+sum((i,b) in S for i,b in enumerate(B)))%2
    return read


def solve(M,y,*,limit=2):
    data,log=alignment(M)
    if data is None:
        return "outside",None,log
    G,shift,colour,B,U=data
    read=dual(M,y)
    if read is None:
        return "empty",None,log+["span"]
    for i,A in enumerate(G):
        for j,x in A.items():
            if i<j and read({(i,x),(j,G[j][i])})!=0:
                return "outside",None,log+["internal parity"]
    offers={}
    sites=[]
    for i,(S,W) in enumerate(zip(B,U)):
        P=[v for v in S if colour[v]]
        C=[v for v in S if not colour[v]]
        if len(P)<len(C):
            P,C=C,P
        if len(P)!=len(C)+1 or any(x not in P for x,_ in W) or len(dict(W))!=len(W):
            return "outside",None,log+["clean"]
        sites.append((P,C))
        for u,v in combinations(W,2):
            d=u[1]^v[1]^shift[u[0]]^shift[v[0]]
            offers.setdefault(d,[]).append((i,u,v))
    taken=set()
    endpoints={}
    forced={}
    allowed=[]
    width=max(max(A) for A in M).bit_length()
    flexible=0
    for pairs in offers.values():
        if len(pairs)==1:
            continue
        if len(pairs)!=2:
            return "outside",None,log+["ambiguous"]
        (i,u,v),(j,w,z)=pairs
        four={u,v,w,z}
        if i==j or len(four)!=4 or taken&four or read(four)!=0:
            return "outside",None,log+["bundle"]
        taken|=four
        signs=[read({u,a}) for a in (w,z)]
        if signs==[None,None]:
            return "outside",None,log+["orientation"]
        flexible+=int(None not in signs)
        if signs[0] is None:
            w,z=z,w
        beta=next(b for b in signs if b is not None)
        # Use the first left port. A matching with the other left port
        # and the opposite right port has the identical total.
        v=z if beta else w
        tag=1<<(width+len(allowed))
        endpoints[tag]=(u,v)
        value=u[1]^v[1]^shift[u[0]]^shift[v[0]]
        allowed.append((i,j,value^tag,tag))
        if beta:
            if i in forced or j in forced:
                return "empty",None,log+["conflict"]
            forced[i]=forced[j]=tag
    if taken!={x for W in U for x in W}:
        return "outside",None,log+["unpaired"]
    old=[(i,j,x,t) for i,j,x,t in allowed if forced.get(i,t)==forced.get(j,t)==t]
    marks,trace=totals(len(B),old,limit)
    log.append(("pairs",len(allowed),flexible,len(forced)//2,trace))
    if marks is None:
        return "outside",None,log
    target=reduce(xor,shift.values(),y)
    if target not in marks:
        return "empty",None,log
    out=[None]*len(M)
    for tag in {x>>width<<width for x in marks[target]}:
        for v,x in endpoints[tag]:
            out[v]=x
    for P,C in sites:
        if not inside(G,out,P,C,None,False):
            return "outside",None,log+["match"]
    assert all(x in A for x,A in zip(out,M)) and reduce(xor,out,0)==y
    return "verified",out,log
