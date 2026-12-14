"""The input orders for merge are lists of pure polars, each suffix first."""
from functools import lru_cache

from inserting_unary_guards_between_ordered_polar_planes import (
    add, basis, data, fill, pack, plane, polar, solver)


def one(i):
    a,b,c,d,e,f=[1<<(j+6*i) for j in range(6)]
    return [{a|b},{b|c,c},{d|e},{c|f,d|f}]


def pair(i):
    R=one(2*i)+one(2*i+1)
    R.extend({x<<(12*i) for x in V} for V in ((1,4,512),(64,256,8)))
    return R


def charge(t):
    return {0}|{x<<(6*i) for i in range(2*t) for x in (16,32)}


def source(t,negative=False):
    if t<1:
        raise ValueError("at least one pair")
    F=[f for i in range(t) for f in pair(i)]+[charge(t)]
    if negative:
        F.append(charge(t)^{0})
    return 12*t,F


def given(t):
    return [[polar(f) for f in one(i)] for i in range(2*t)]


def merge(n,rows,orders,limit=1,log=None):
    """Minimize outputs over shuffles of the supplied local lists.

    A nonnegative limit counts charged plane steps, excluding a constant
    contradiction. Use None to run a full prefix search. The polynomial
    bounds require a fixed limit or a fixed number of components.
    """
    if limit is not None and (not isinstance(limit,int) or limit<0):
        raise ValueError("a nonnegative cap or None is required")
    F,word,cols=data(n,rows)
    O=[list(map(set,r)) for r in orders if r]
    concat=[p for r in O for p in r]
    if fill(n,F,concat) is None:
        return
    P=[[plane(n,p) for p in r] for r in O]
    I=[basis(z for Q in r for z in Q) for r in P]
    if len(basis(z for B in I for z in B))!=sum(map(len,I)):
        return
    H=solver([word(polar(f)) for f in F])[1]
    A=basis(pack(add(F,z))>>1 for z in H)
    eps=int(solver(cols)[0](word({0})) is not None)
    start=tuple(map(len,O))

    @lru_cache(None)
    def moves(s):
        # For both normals of a candidate to lie in the span of the other
        # columns, relations must project surjectively onto its two slots.
        X=A.copy()
        slots=[]
        for i,t in enumerate(s):
            for j in range(t):
                if j+1==t:
                    slots.append((i,len(X)))
                X.extend(P[i][j])
        rel=solver(X)[1]
        for i,j in slots:
            if len(basis((z>>j)&3 for z in rel))<2:
                return 0,(i,)
        return 1,tuple(i for i,_ in slots)

    def drop(s,i):
        return s[:i]+(s[i]-1,)+s[i+1:]

    @lru_cache(None)
    def visit(s,left):
        suffix=[]
        while any(s):
            cost,choices=moves(s)
            if cost:
                break
            i=choices[0]
            s=drop(s,i)
            suffix.append((i,s[i]))
        tail=tuple(reversed(suffix))
        if not any(s):
            return 0,tail
        if left==0:
            return
        best=None
        for i in choices:
            child=drop(s,i)
            answer=visit(child,None if left is None else left-1)
            if answer is not None:
                value,path=answer
                if best is None or value+1<best[0]:
                    best=(value+1,path+((i,child[i]),)+tail)
                    if not value:
                        break
        return best

    answer=visit(start,limit)
    if answer is not None:
        cost,path=answer
        W=fill(n,F,[O[i][j] for i,j in path])
        assert W is not None and len(W.outputs)==cost+eps
        if log is not None:
            log.append((cost,moves.cache_info().currsize,path))
        return W
