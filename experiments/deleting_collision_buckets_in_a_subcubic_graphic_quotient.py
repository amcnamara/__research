"""A replacement for known at projected degree three after taking periods.

The plane p,q is given in the original coordinates. A component of projected
rank at most three contributes at most 32 reachable sums, including the marks.
"""
from functools import reduce
from itertools import combinations
from operator import xor

from recovering_a_hidden_parity_above_graphic_menu_differences import (
    bounded,parity_problem,project,realize,solver)
from separating_a_hidden_plane_by_the_rank_between_choice_columns import basis


def force(M,y,i,a,b,p,q,backend):
    shift=a^b
    line=project(p,shift) or project(q,shift)
    assert line
    lookup=[{project(x,shift):x for x in sorted(T,reverse=True)}
            for j,T in enumerate(M) if j!=i]
    menus=[set(T) for T in lookup]
    t=project(y^a,shift)
    D=sorted({project(x^z,line) for T in menus for x,z in combinations(T,2)}-{0})
    if solver(D)[0](project(t,line)) is None:
        return "empty",None
    realization=realize(D)
    if realization is None:
        return "outside",None
    st,out,_=parity_problem(menus,t,line,realization,backend)
    if out is None:
        return st,None
    w=[L[x] for L,x in zip(lookup,out)]
    value=reduce(xor,w,y)
    assert value in (a,b)
    w.insert(i,value)
    return "verified",w


def pieces(M,y,proj):
    """Join basis elements co-occurring in a fundamental circuit."""
    origin=[min(A) for A in M]
    menus=[{a^o:a for a in A} for A,o in zip(M,origin)]
    t=reduce(xor,origin,y)
    D=sorted({proj(a^b) for A in menus for a,b in combinations(A,2)}-{0})
    B=basis(D)
    coords=solver(B)[0]
    units=[1<<i for i in range(len(B))]
    parts=units[:]
    for v in D:
        mask=coords(v)
        merged=reduce(int.__or__,[r for r in parts if r&mask],0)
        parts=[r for r in parts if not r&mask]+[merged]
    dims=[r.bit_count() for r in parts]
    target=coords(proj(t))
    if target is None:
        return "empty",None,dims
    if max(dims,default=0)>3:
        return "outside",None,dims
    groups={r:[] for r in parts}
    for j,A in enumerate(menus):
        support=reduce(int.__or__,(coords(proj(x)) for x in A),0)
        if support:
            r,=[c for c in parts if c&support]
            groups[r].append(j)
        else:
            assert len(A)==1
    obtained={0:{}}
    for r,g in groups.items():
        local={0:{}}
        for j in g:
            local={a^x:L|{j:v} for a,L in local.items() for x,v in menus[j].items()}
            assert len(local)<=32
        live={x:L for x,L in local.items() if coords(proj(x))==r&target}
        obtained={a^x:L|V for a,L in obtained.items() for x,V in live.items()}
        assert len(obtained)<=4
    if t not in obtained:
        return "empty",None,dims
    return "verified",[obtained[t].get(j,o) for j,o in enumerate(origin)],dims


def degree_three(M,y,p,q,*,backend=bounded):
    """Only call with an exact one-bit matching backend or a capped one."""
    if not p or not q or p==q:
        return "outside",None,[]
    if any(not T for T in M):
        return "empty",None,[]
    shifts=[min(T) for T in M]
    B=[{a^s for a in T} for T,s in zip(M,shifts)]
    t=reduce(xor,shifts,y)
    def proj(x):
        return min(x,x^p,x^q,x^p^q)
    def finish(w):
        out=[a^s for a,s in zip(w,shifts)]
        assert all(a in T for a,T in zip(out,M)) and reduce(xor,out,0)==y
        return "verified",out,log
    log=[]
    unknown=False
    singles=[]
    for i,T in enumerate(B):
        bags={}
        for x in sorted(T):
            bags.setdefault(proj(x),[]).append(x)
        singles.append({L[0] for L in bags.values() if len(L)==1})
        for L in bags.values():
            for b in L[1:]:
                st,w=force(B,t,i,L[0],b,p,q,backend)
                log.append(("pair",i,st))
                if w is not None:
                    return finish(w)
                unknown|=st=="outside"
    if all(singles):
        st,w,dims=pieces(singles,t,proj)
        log.append(("ranks",dims))
        if w is not None:
            return finish(w)
        unknown|=st=="outside"
    return ("outside" if unknown else "empty"),None,log


def triangles(k):
    M=[]
    for i in range(k):
        a=4<<(3*i)
        b=a<<1
        c=a<<2
        d=4<<(3*((i+1)%k))
        M+=[[0,a|b,b|c,(a|c)^2] for _ in range(2)]
        M.append([0,1,b|d])
    return M
