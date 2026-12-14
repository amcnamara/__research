"""Bounded trace tests for the cocycles of graph lifts. Binary columns only."""
from functools import reduce
from itertools import combinations
from operator import xor

from reading_short_rows_on_a_connected_two_mark_graph import (
    basis,bits,residual,solver,sum_at)


def low_trace(D,h=2,log=None,cap=None,require_stars=True):
    """Deterministic truncated packing. The optional cap can only shorten it.

    The equal-degree target is inferred from the column and rank counts.
    Stop early if a valid labelled incidence with its kernel is already exposed.
    """
    m=len(D)
    r=len(basis(D))
    n=r-h+1
    if n<2 or not m or (2*m)%n or len(set(D))!=m or 0 in D:
        return
    d=2*m//n
    words=set()
    load=[0]*m
    rounds=8*d*m.bit_length()
    for j in range(1,1+min(cap or rounds,rounds)):
        order=sorted(range(m),key=load.__getitem__)
        # Drop dependent columns in this order. The first r-h choices
        # minimize the total weight of a truncated basis.
        skip={v.bit_length()-1 for v in solver([D[i] for i in order])[1]}
        I=[i for u,i in enumerate(order) if u not in skip]
        assert len(I)==r
        for i in I[:r-h]:
            load[i]+=1
        pre=solver([D[i] for i in I])[0]
        R=[0]*r
        for k,e in enumerate(D):
            for i in bits(pre(e)):
                R[i]|=1<<k
        extras=[0]
        for b in R[r-h:]:
            extras.extend([u^b for u in extras])
        A=[0]+R[:r-h]
        for b in extras:
            if 0<b.bit_count()<=d:
                words.add(b)
            for x,y in combinations(A,2):
                z=x^y^b
                if z.bit_count()<=d:
                    words.add(z)
        done=d*max(load)<3*j
        if log is not None:
            log.append((j,len(words),max(load),done))
        if require_stars and len(words)==n and len(basis(sorted(words)))==n-1:
            rows=sorted(words)
            if all(z.bit_count()==d for z in rows):
                inc=[sum(((z>>i)&1)<<b for b,z in enumerate(rows)) for i in range(m)]
                if all(x.bit_count()==2 for x in inc):
                    W=residual(D,rows)
                    assert len(W)==h
                    return W,inc
        if done:
            if not require_stars:
                return sorted(words)
            return


def mixed(D,seed):
    from random import Random
    rng=Random(seed)
    X=sorted(D)
    rng.shuffle(X)
    X.extend([1,2])
    n=max(X).bit_length()
    for sign in (0,1,0):
        S=[(1<<i)|(rng.randrange(1<<i) if not sign else rng.randrange(1<<(n-i-1))<<(i+1))
           for i in range(n)]
        X=[sum_at(S,x) for x in X]
    return X[:-2],X[-2:]


def differences(M):
    return sorted({a^b for T in M for a,b in combinations(T,2)})

def star_cover(D,words,h=2):
    """Discard extra cosets, allowing ties at the average vertex degree."""
    n=len(basis(D))+1-h
    if not words or n<2 or 2*len(D)%n:
        return
    d=2*len(D)//n
    W=[v for v in words if v.bit_count()==d]
    if not n<=len(W)<=n+5*((1<<h)-1):
        return
    spans=[sum(((v>>i)&1)<<j for j,v in enumerate(W)) for i in range(len(D))]
    rejected=set()
    def trim(mask):
        if mask in rejected or mask.bit_count()<n:
            return
        rejected.add(mask)
        counts=[(a&mask).bit_count() for a in spans]
        if min(counts)<2:
            return
        if mask.bit_count()==n:
            assert max(counts)==2
            rows=[W[i] for i in bits(mask)]
            if len(basis(rows))!=n-1:
                return
            return rows
        j=counts.index(max(counts))
        assert counts[j]>2
        for i in bits(mask&spans[j]):
            keep=trim(mask^(1<<i))
            if keep is not None:
                return keep
    rows=trim((1<<len(W))-1)
    if rows is not None:
        return residual(D,rows),[sum(((z>>i)&1)<<b for b,z in enumerate(rows))
                                 for i in range(len(D))],len(rejected)


def detect(D,h=2,log=None,cap=None):
    words=low_trace(D,h,log,cap,require_stars=False)
    if words is not None:
        return star_cover(D,words,h)


def recover(M,y,backend=None):
    from retaining_both_marks_on_projected_choice_menus import known,bounded
    D=differences(M)
    pre,relations=solver(D)
    rounds=[]
    R=detect(D,log=rounds)
    if R is None:
        return "outside",None,rounds[-1:]
    U,E,nodes=R
    assert len(U)==2 and all(e.bit_count()==2 for e in E)
    assert all(sum_at(E,x)==0 for x in relations)
    def image(x):
        return sum_at(E,pre(x))
    assert all(image(x)==0 for x in U)
    status,out,log=known(M,y,*U,realization=(image,None),backend=backend or bounded)
    return status,out,[rounds[-1],nodes,U,log]


def read(C,backend=None):
    from reading_short_rows_on_a_connected_two_mark_graph import acquire,choices,values
    C=tuple(map(tuple,C))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in C):
        return "outside",None,[]
    parsed=acquire(C)
    if not parsed:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    got=choices(n,F)
    if got is None:
        return "outside",None,[]
    M,y,back=got
    if back is None:
        return "empty",None,["local"]
    status,out,log=recover([set(X) for X in M],y,backend)
    if out is None:
        return status,None,log
    x=back(sum(T[a] for T,a in zip(M,out)))
    assert x is not None and not values(F,x)
    word=expand(x)
    assert set(word)=={abs(a) for c in C for a in c}
    assert all(any(word[abs(a)]==int(a>0) for a in c) for c in C)
    return status,word,log
