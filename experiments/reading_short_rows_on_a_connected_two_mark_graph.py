"""Public row supports in distinct menu differences.

The code uses no binary lift recognition. It grants a supplied-mark matching
backend after recovering a graphic projection. The default is exact on small
matching components and returns outside on overflow.
"""
from functools import reduce
from itertools import combinations
from operator import xor

from recovering_a_hidden_parity_above_graphic_menu_differences import (
    acquire,choices,parity_problem,select,values)
from retaining_both_marks_on_projected_choice_menus import bounded,known
from separating_a_hidden_plane_by_the_rank_between_choice_columns import (
    basis,quotient,realize,solver)


def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b


def sum_at(D,x):
    return reduce(xor,(D[i] for i in bits(x)),0)


def short_words(D,d):
    """Match supports with identical syndrome under a basis of relations."""
    _,rel=solver(D)
    H=[sum(((r>>i)&1)<<j for j,r in enumerate(rel)) for i in range(len(D))]
    small={}
    for i in range(d//2+1):
        for t in combinations(range(len(D)),i):
            small.setdefault(reduce(xor,(H[j] for j in t),0),[]).append(sum(1<<j for j in t))
    out=set()
    for i in range((d+1)//2+1):
        for t in combinations(range(len(D)),i):
            v=reduce(xor,(H[j] for j in t),0)
            x=sum(1<<j for j in t)
            out.update(y^x for y in small.get(v,()))
    return sorted(out-{0},key=lambda x:(x.bit_count(),x))


def residual(D,W):
    """Return a basis in original coordinates of the common annihilator."""
    B=basis(D)
    pos={x:i for i,x in enumerate(D)}
    cols=[sum(((w>>pos[x])&1)<<j for j,w in enumerate(W)) for x in B]
    return [sum_at(B,y) for y in solver(cols)[1]]


def image_with(U,D):
    if len(U)==2:
        p,q=sorted(U,reverse=True)
        q=min(p^q,q)
        p=min(p^q,p)
        U=[p,q]
    return realize({quotient(x,U) for x in D}-{0})


def direct(M,y,D,U,backend,pair):
    # M contains zero in each menu.
    if not U:
        return select(M,y)
    if len(U)==2:
        return pair(M,y,*U,backend=backend)
    R=image_with(U,D)
    if R is None:
        return "outside",None,[]
    return parity_problem(M,y,U[0],R,backend)


def partial(M,S):
    """Every set contains zero. S is the set of positive columns."""
    affected=[i for i,X in enumerate(M) if X&S]
    L={0:()}
    for i in affected:
        L={x^y:P+(y,) for x,P in L.items() for y in sorted(M[i])}
        assert len(L)<=1<<len(S)
    return affected,L


def search(M,y,h,d,high,backend,pair):
    D=sorted({a^b for X in M for a,b in combinations(X,2)})
    if solver(D)[0](y) is None:
        return "empty",None,["span"]
    if not h or not D:
        return direct(M,y,D,[],backend,pair)
    W=basis(short_words(D,d))
    P=residual(D,W)
    log=[("rank",len(D),len(W)+len(P),len(W),len(P))]
    if len(P)<=h+high:
        L=[0]
        for v in P:
            L.extend([x^v for x in L])
        for k in range(min(h,len(P)),-1,-1):
            for U in combinations(L[1:],k):
                st,z,data=direct(M,y,D,U,backend,pair)
                if st!="outside":
                    return st,z,log+[("project",U,data)]
    for j,w in enumerate(W):
        I,L=partial(M,{D[i] for i in bits(w)})
        J=sorted(set(range(len(M)))-set(I))
        rest=[M[i] for i in J]
        row=("support",j+1,w.bit_count(),len(I),len(L))
        complete=True
        traces=[]
        for t,V in L.items():
            st,z,data=search(rest,y^t,h-1,d,high,backend,pair)
            traces.append((st,data))
            if st=="verified":
                out=[None]*len(M)
                for i,x in zip(I,V):
                    out[i]=x
                for i,x in zip(J,z):
                    out[i]=x
                return st,out,log+[row,("sum",t,data)]
            complete&=st=="empty"
        if complete:
            return "empty",None,log+[row,("excluded",traces)]
    return "outside",None,log


def solve(M,y,d=4,high=0,backend=bounded,pair=known):
    if not all(M):
        return "empty",None,["local"]
    base=list(map(min,M))
    sets=[{x^a for x in X} for X,a in zip(M,base)]
    st,z,log=search(sets,reduce(xor,base,y),2,d,high,backend,pair)
    if z is not None:
        z=[x^a for x,a in zip(z,base)]
        assert all(x in X for x,X in zip(z,M)) and reduce(xor,z,0)==y
    return st,z,log


def read(rows,**kw):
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
    status,out,log=solve(M,y,**kw)
    if out is None:
        return status,None,log
    w=back(sum(T[a] for T,a in zip(M,out)))
    assert w is not None and not values(F,w)
    word=expand(w)
    assert set(word)=={abs(a) for c in rows for a in c}
    assert all(any(word[abs(a)]==int(a>0) for a in c) for c in rows)
    return status,word,log
