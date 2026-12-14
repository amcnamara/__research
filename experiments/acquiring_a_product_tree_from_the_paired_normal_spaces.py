"""Oum--Seymour bag splitting for explicit paired binary columns."""
from functools import lru_cache

from retaining_product_pairs_through_private_linear_pins import (
    complete, basis, bits, balanced, evaluate_pairs)


def add(R,x):
    while x:
        j=x.bit_length()
        if j not in R:
            R[j]=x
            return True
        x^=R[j]
    return False


def constrained(f,full,left,right,early=0):
    """Minimize under left in and right out, or stop at any value below early.

    f is submodular, integer, nonnegative, singleton changes bounded by two.
    Return the attaining subset. Use the scaled unit cube with denominator 4p.
    """
    assert not left&right
    free=list(bits(full^(left|right)))
    p=len(free)
    initial=f(left)
    best,Z=initial,left
    if not p or initial<early or not initial:
        return Z
    x={i:0 for i in free}
    avg=x.copy()
    for run in range(1,4*p*p+2):
        chain=sorted(free,key=lambda i:-x[i])
        start,s=left,initial
        for i in chain:
            start|=1<<i
            z=f(start)
            if z<best:
                best,Z=z,start
                if z<early or z==0:
                    return Z
            g=z-s
            assert -2<=g<=2
            x[i]=max(0,min(4*p,x[i]-g))
            avg[i]+=g
            s=z
        if (initial-best+1)*run+sum(min(0,u) for u in avg.values())>0:
            break
    return Z


def acquire_tree(planes,k,log=None):
    """Return a nested binary tree or None for certified width > k.

    Each entry gives two column masks. Use at least two sites.
    """
    n=len(planes)
    if n<2 or k<0:
        raise ValueError("need a nonnegative width and two sites")
    full=(1<<n)-1
    if any(a<0 or b<0 for a,b in planes):
        raise ValueError("negative vector")
    def space(S):
        return [a for i in bits(S) for a in planes[i]]
    total=len(basis(space(full)))
    @lru_cache(maxsize=16384)
    def f(S):
        return len(basis(space(S)))+len(basis(space(full^S)))-total
    single=max(f(1<<i) for i in range(n))
    if single>k:
        return
    cap=3*k+single

    def divide(B):
        J=list(bits(B))
        # Try direct splits before finding a weighted set in the complement.
        half=sum(1<<i for i in J[:len(J)//2])
        if max(f(half),f(B^half))<=cap:
            return half
        for i in J:
            if f(B^(1<<i))<=cap:
                return 1<<i
        assert 3*k<f(B)<=cap
        outside={}
        union={}
        for v in space(B):
            add(union,v)
        weights={}
        for i in bits(full^B):
            for v in planes[i]:
                if add(outside,v) and not add(union,v):
                    weights[i]=weights.get(i,0)+1
        assert sum(weights.values())==f(B)
        X=list(weights)
        side=sum(1<<i for i in X)
        attempts=0
        for u in range(1,1<<(len(X)-1)):
            w=sum(weights[X[i]] for i in bits(u))
            threshold=min(w,f(B)-w)
            if threshold<=k:
                continue
            left=sum(1<<X[i] for i in bits(u))
            attempts+=1
            Z=constrained(f,full,left,side^left,threshold)
            if f(Z)<threshold:
                if log is not None:
                    log.append((B,f(B),attempts,f(Z)))
                split=B&Z
                assert split and split!=B and max(f(split),f(B^split))<f(B)
                return split
        if log is not None:
            log.append((B,f(B),attempts,None))
        return None

    stack=[full]
    out=[]
    while stack:
        S=stack.pop()
        if not S:
            b=out.pop()
            out.append((out.pop(),b))
        elif S&(S-1):
            a=divide(S)
            if a is None:
                return
            stack.extend([0,S^a,a])
        else:
            out.append(S.bit_length()-1)
    return out[0]


def recover(n,pairs,eqs,k,Q=(),*,later=False,log=None,trace=None):
    """Search from just the received factors, affine rows and a width cap."""
    if k<0:
        raise ValueError("need nonnegative width")
    m=len(pairs)
    T=balanced(tuple(range(m))) if m else None
    if m>1:
        initial=complete(n,pairs,eqs,T)
        if initial is None:
            return "empty",[]
        H=initial[3]
        T=acquire_tree([tuple(H[i:i+2]) for i in range(0,2*m,2)],k,log)
        if T is None:
            return "outside",[]
    return evaluate_pairs(n,pairs,eqs,T,Q,1<<min(3*k+2,2*m),trace,later=later)
