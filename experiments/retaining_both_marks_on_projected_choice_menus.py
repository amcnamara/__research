"""Supplied two-dimensional quotient. Return one original entry per menu.

A backend takes (n, (u,v,colour) edges) and returns attainable colours with
matching edge indices. None means outside its guarantee. The default uses
the previous exact bounded-component checker.
"""
from functools import reduce
from itertools import combinations
from operator import xor

from cographic_local_normals import perfect_matching
from recovering_a_hidden_parity_above_graphic_menu_differences import (
    bounded,chart,network,realize,solver)


def ordinary(n,E):
    G=[[] for _ in range(n)]
    order={}
    for i,(a,b,c) in enumerate(E):
        assert c==0
        G[a].append(b)
        G[b].append(a)
        order[a,b]=order[b,a]=i
    mate=perfect_matching(G)
    if mate is None:
        return {}
    return {0:[order[i,j] for i,j in enumerate(mate) if i<j]}


def drop(a):
    """Project the low two bits along nonzero a, retaining the incidence."""
    assert 0<a<4
    mask=(0,2,1,3)[a]
    return lambda x:(x&~3)^((x&mask).bit_count()&1)


def paired(A,t,backend,log):
    """At most one entry per incidence. Use all original marks in the readback."""
    images=[{v>>2:v for v in X} for X in A]
    assert all(T.get(0)==0 and len(T)==len(X) for T,X in zip(images,A))
    n,raw,detail=network(images,t>>2,1)
    E=[(a,b,reduce(xor,(x&3 for _,x in used),0)) for a,b,_,used in raw]
    result=(backend if any(c for _,_,c in E) else ordinary)(n,E)
    need=t&3
    log.append(("match",n,len(E),detail,need,None if result is None else sorted(result)))
    if result is None:
        return "outside",None
    if need not in result:
        return ("empty" if getattr(result,"complete",True) else "outside"),None
    matched=[]
    out=[0]*len(A)
    for j in result[need]:
        a,b,_,used=raw[j]
        matched.extend([a,b])
        for i,x in used:
            out[i]^=x
    assert sorted(matched)==list(range(n))
    assert all(x in X for x,X in zip(out,A)) and reduce(xor,out,0)==t
    return "verified",out


def choose(A,t,backend,log):
    reps=[]
    unknown=False
    for i,X in enumerate(A):
        buckets={}
        for x in sorted(X):
            old=buckets.setdefault(x>>2,x)
            if x==old:
                continue
            # Force a pair and preserve just the remaining bit.
            f=drop(old^x)
            maps=[{f(v):v for v in sorted(Y,reverse=True)}
                  for j,Y in enumerate(A) if j!=i]
            log.append(("force",i,old,x))
            st,z=choose([set(L) for L in maps],f(t^old),backend,log)
            if z is not None:
                out=[L[v] for L,v in zip(maps,z)]
                a=reduce(xor,out,t)
                assert a in (old,x)
                out.insert(i,a)
                return "verified",out
            unknown|=st=="outside"
        reps.append(set(buckets.values()))
    st,out=paired(reps,t,backend,log)
    return ("outside",None) if unknown and out is None else (st,out)


def known(M,y,p,q,*,realization=None,backend=bounded):
    """p,q are independent masks in the original syndrome coordinates."""
    if any(not T for T in M):
        return "empty",None,[]
    p,q=max(p,q),min(p,q)
    if not q or q==p:
        return "outside",None,[]
    q=min(q,q^p)
    p=min(p,p^q)
    def mark(x):
        return ((x>>(p.bit_length()-1))&1)+2*((x>>(q.bit_length()-1))&1)
    def proj(x):
        return x^(0,p,q,p^q)[mark(x)]
    shifts=[min(T) for T in M]
    B=[{x^s for x in T} for s,T in zip(shifts,M)]
    target=reduce(xor,shifts,y)
    D=sorted({proj(a^b) for T in B for a,b in combinations(T,2)}-{0})
    if solver(D)[0](proj(target)) is None:
        return "empty",None,["span"]
    if D:
        R=realize(D) if realization is None else realization
        if R is None:
            return "outside",None,["graphic"]
        image=chart(D,R[0])
    else:
        image=lambda _:0
    def code(x):
        return (image(proj(x))<<2)^mark(x)
    L=[{code(x):x^s for x in T} for s,T in zip(shifts,B)]
    assert all(len(a)==len(b) for a,b in zip(L,M))
    log=[]
    st,z=choose([set(T) for T in L],code(target),backend,log)
    if z is None:
        return st,None,log
    out=[T[v] for T,v in zip(L,z)]
    assert reduce(xor,out,0)==y and all(v in T for v,T in zip(out,M))
    return st,out,log
