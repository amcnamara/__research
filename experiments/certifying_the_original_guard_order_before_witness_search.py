"""Recognize a hidden ordered quadratic space with at most h additional rows.

The public input is just the list of row polynomials. No constant-contradiction
test or feasible point is used. The check() verifier needs only elimination
and multiplication of affine forms. The parameter h is fixed for the clock.
"""
from typing import NamedTuple

from choosing_two_affine_factors_by_their_common_difference import (
    apply, insert, pack, solver, terms, thin, unpack)
from keeping_an_extra_test_live_on_mixed_quadratic_rows import (
    sections, projected, divide)
from recognizing_a_mixed_guard_span_with_one_extra_quadratic import (
    chart, peel, ordered)


class Certificate(NamedTuple):
    # Affine bit masks with the constant in bit zero. Flags use the original
    # coordinates, activations use the new flag coordinates.
    flags: tuple
    activations: tuple
    # For each slot, a mask selecting a sum of supplied rows. Free slots
    # use zero. Extra entries are zero-based indices of supplied rows.
    selectors: tuple
    extra: tuple


def data(n,rows):
    if n<0:
        raise ValueError("negative number of bits")
    F=[set(f) for f in rows]
    if any(t<0 or t>>n or t.bit_count()>2 for f in F for t in f):
        raise ValueError("expected quadratic Boolean rows")
    pos={t:i for i,t in enumerate(terms(n,2))}
    def word(f):
        return sum(1<<pos[t] for t in f)
    return F,word,[word(f) for f in F]


def product(g,a):
    out=set()
    for x in g:
        for y in a:
            out^={x|y}
    return out


def check(n,rows,h,w):
    """Independently reconstruct the whole row span from a proposed chart."""
    _,word,columns=data(n,rows)
    if not isinstance(w,Certificate) or not all(isinstance(a,tuple) for a in w):
        return False
    G,A,S,E=w
    if len(E)>h or any(len(p)!=n for p in (G,A,S)):
        return False
    if any(not isinstance(x,int) or x<0 for a in w for x in a):
        return False
    if any(x>>(n+1) for x in G+A) or any(x>>len(columns) for x in S):
        return False
    if any(i>=len(columns) for i in E):
        return False
    if solver([g>>1 for g in G])[1]:
        return False
    basis={}
    for i,(g,a,s) in enumerate(zip(G,A,S)):
        if (a>>1)&((1<<(i+1))-1):
            return False
        if not a:
            if s:
                return False
            continue
        gate=(a&1)^apply(G,a>>1)
        q=word(product(unpack(g),unpack(gate)))
        if q!=apply(columns,s) or insert(basis,q) is None:
            return False
    for i in E:
        if insert(basis,columns[i]) is None:
            return False
    return all(insert(basis,c) is None for c in columns)


def write(n,word,columns,path):
    slots=chart(n,path)
    G=tuple(pack(g) for g,_ in slots)
    names=solver([g>>1 for g in G])[0]
    rows=solver(columns)[0]
    A=[]
    S=[]
    piv={}
    for g,a in slots:
        x=pack(a)
        v=names(x>>1)
        A.append((v<<1)|(x^apply(G,v)))
        w=word(product(g,a))
        S.append(rows(w) if w else 0)
        insert(piv,w)
    E=tuple(i for i,c in enumerate(columns) if insert(piv,c) is not None)
    return Certificate(G,tuple(A),tuple(S),E)


def inside(n,F,h,trace):
    if h<0 or len(F)>n+h:
        return
    if len(F)<=h:
        return []
    if not h:
        return ordered(n,F)
    G,lost=sections(n,F,h)
    if lost:
        trace.append(("complement",len(lost)))
        return inside(n,G,h-len(lost),trace)
    R,heads=peel(n,G)
    if heads:
        trace.append(("peel",len(heads)))
    if len(R)<=h:
        return heads
    for mask,r,d,p,kind in projected(n,R,h):
        K,_=divide(R,mask)
        log=[]
        W=inside(n,K,h-1,log)
        if W is not None:
            trace.append((kind,mask,r,d,p))
            trace.extend(log)
            return W+heads
    return None


def recognize(n,rows,h=2,trace=None):
    """Return a least-size complement through h. None means outside that bound."""
    if not isinstance(h,int) or h<0:
        raise ValueError("expected nonnegative integral bound")
    R,word,columns=data(n,rows)
    F=thin(n,R)
    for k in range(max(0,len(F)-n),min(h,len(F))+1):
        log=[]
        W=inside(n,F,k,log)
        if W is not None:
            result=write(n,word,columns,W)
            assert check(n,R,k,result) and len(result.extra)==k
            if trace is not None:
                trace.extend(log)
            return result
    return None


def lift_mask(n,F,mask,child):
    """Keep the flag chart for divide(F,mask)[0] and restore one row.

    Here F is an independent row list. The selectors are rewritten in F,
    and the completion uses supplied rows, including in inconsistent cases.
    """
    if mask<=0 or mask>>len(F) or len(thin(n,F))!=len(F):
        raise ValueError("need a hyperplane in an independent row list")
    K,_=divide(F,mask)
    if not check(n,K,len(K),child):
        raise ValueError("unverified kernel certificate")
    j=mask.bit_length()-1
    U=[(1<<i)^((1<<j) if mask>>i&1 else 0) for i in range(len(F)) if i!=j]
    S=tuple(apply(U,s) for s in child.selectors)
    _,_,cols=data(n,F)
    piv={}
    for a in S:
        insert(piv,apply(cols,a))
    E=tuple(i for i,c in enumerate(cols) if insert(piv,c) is not None)
    answer=Certificate(child.flags,child.activations,S,E)
    assert len(E)==1+len(child.extra) and check(n,F,len(E),answer)
    return answer
