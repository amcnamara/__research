"""A fixed-dimensional projection from unlabelled menu differences.

Use only columns of the public matrix. The caller need not supply a partition,
a tree, a graphic model, or an even-cycle recognition oracle.
"""
from collections import deque
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random

from recovering_a_hidden_parity_above_graphic_menu_differences import (
    acquire,choices,realize,solver,values)


def basis(E):
    E=list(E)
    skip={x.bit_length()-1 for x in solver(E)[1]}
    return [x for j,x in enumerate(E) if j not in skip]


def overlap(A,B):
    A,B=basis(A),basis(B)
    return basis(reduce(xor,(x for i,x in enumerate(A) if z>>i&1),0)
                 for z in solver(A+B)[1])


def separation(D,S,T):
    """Minimum connectivity with prescribed sides, by matroid intersection."""
    S,T=sorted(S),sorted(T)
    rest=sorted(set(D)-set(S)-set(T))
    assert set(S).isdisjoint(T) and set(S+T)<=set(D)
    L,R=basis(S),basis(T)
    I=set()
    # Warm start with a maximal common independent set.
    piv=[{},{}]
    def insert(P,x,commit):
        while x:
            j=x.bit_length()-1
            if j not in P:
                if commit:
                    P[j]=x
                return True
            x^=P[j]
        return False
    for P,E in zip(piv,(L,R)):
        for x in E:
            added=insert(P,x,True)
            assert added
    for x in rest:
        if all(insert(P,x,False) for P in piv):
            I.add(x)
            for P in piv:
                added=insert(P,x,True)
                assert added
    while True:
        base=sorted(I)
        a=solver(L+base)[0]
        b=solver(R+base)[0]
        pred={}
        todo=deque()
        sink=set()
        edges={x:[] for x in rest}
        for e in rest:
            if e in I:
                continue
            left,right=a(e),b(e)
            if left is None:
                todo.append(e)
                pred[e]=None
            else:
                mask=left>>len(L)
                while mask:
                    bit=mask&-mask
                    edges[base[bit.bit_length()-1]].append(e)
                    mask^=bit
            if right is None:
                sink.add(e)
            else:
                mask=right>>len(R)
                while mask:
                    bit=mask&-mask
                    edges[e].append(base[bit.bit_length()-1])
                    mask^=bit
        while todo:
            x=todo.popleft()
            if x in sink:
                while x is not None:
                    I.symmetric_difference_update([x])
                    x=pred[x]
                break
            for y in edges[x]:
                if y not in pred:
                    pred[y]=x
                    todo.append(y)
        else:
            A=S+[x for x in rest if x not in pred]
            B=T+sorted(pred)
            W=overlap(A,B)
            assert len(W)==len(I)+len(L)+len(R)-len(basis(D))
            return A,B,W


def cuts(D,h=2):
    """Start with round-robin seeds, then include every disjoint pair."""
    E=sorted(set(D))
    rng=Random(37)
    rng.shuffle(E)
    k=h+1
    for _ in range(64):
        for i in range(0,len(E)-2*k+1,2*k):
            yield E[i:i+k],E[i+k:i+2*k]
        rng.shuffle(E)
    for X in combinations(E,2*k):
        for L in combinations(X[1:],k-1):
            S=[X[0],*L]
            yield S,sorted(set(X)-set(S))


def quotient(x,W):
    for p in W:
        x=min(x,x^p)
    return x


def projections(D,h=2,limit=None):
    """Supply a sound list. A limit is only for experiments outside the promise."""
    D=sorted(set(D)-{0})
    seen=set()
    for i,(S,T) in enumerate(cuts(D,h),1):
        if limit is not None and i>limit:
            break
        A,B,W=separation(D,S,T)
        if len(W)!=h:
            continue
        key=tuple(sorted(W,reverse=True))
        if key in seen:
            continue
        seen.add(key)
        # Echelon basis, so quotient is linear.
        U=[]
        for w in W:
            v=quotient(w,U)
            assert v
            U=sorted([min(x,x^v) for x in U]+[v],reverse=True)
        R=realize({quotient(x,U) for x in D}-{0})
        if R is not None:
            yield U,R,(i,len(A),len(B))


def choose(M,y,known,limit=None):
    D={x^z for X in M for x,z in combinations(X,2)}
    for U,_,log in projections(D,limit=limit):
        status,out,data=known(M,y,*U)
        if status=="outside":
            continue
        if status=="verified":
            assert len(out)==len(M) and all(x in T for x,T in zip(out,M))
            assert reduce(xor,out,0)==y
        else:
            assert status=="empty" and out is None
        return status,out,[log,U,data]
    return "outside",None,[]


def read(rows,known,limit=None):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if not parsed:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    result=choices(n,F)
    if result is None:
        return "outside",None,[]
    M,y,back=result
    if back is None:
        return "empty",None,["local"]
    status,out,log=choose([set(X) for X in M],y,known,limit)
    if out is None:
        return status,None,log
    w=back(sum(T[a] for T,a in zip(M,out)))
    assert w is not None and not values(F,w)
    word=expand(w)
    assert set(word)=={abs(a) for c in rows for a in c}
    assert all(any(word[abs(a)]==int(a>0) for a in c) for c in rows)
    return status,word,log
