"""Read odd vertex demands from pair differences of translated choice sets."""
from functools import reduce
from itertools import combinations
from operator import xor

from cographic_local_normals import perfect_matching
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from matching_the_affine_syndromes_of_hidden_choice_blocks import (
    acquire,choices,solver,values)


def realize(D,force=False):
    """Every label is retained in the original binary coordinates."""
    D=sorted(D)
    dependent={z.bit_length()-1 for z in solver(D)[1]}
    B=[x for j,x in enumerate(D) if j not in dependent]
    encode=solver(B)[0]
    columns=list(map(encode,D))
    try:
        edges=graphic_edges(columns,len(B),force_recognition=force)
    except FileNotFoundError:
        return
    if edges is None:
        return
    inc={x:(1<<u)^(1<<v) for x,(u,v) in zip(D,edges)}
    def image(x):
        c=encode(x)
        if c is not None:
            return reduce(xor,(inc[v] for j,v in enumerate(B) if c>>j&1),0)
    assert all(v.bit_count()==2 and image(x)==v for x,v in inc.items())
    return image,inc


def origin(M,inc):
    """Locate the vertex of the minimum entry in this particular realization."""
    a=min(M)
    edges=[inc[a^b] for b in M if b!=a]
    u=reduce(int.__and__,edges)
    if not u:
        return
    u&=-u
    return {u if b==a else u^inc[a^b]:b for b in M}


def assign(tables,demand):
    required=[1<<j for j in range(demand.bit_length()) if demand>>j&1]
    k=len(tables)
    N=k+len(required)
    graph=[[] for _ in range(N)]
    pick={}
    for i,T in enumerate(tables):
        for j in range(i+1,N):
            common=T.keys() & (tables[j].keys() if j<k else {required[j-k]})
            if common:
                graph[i].append(j)
                graph[j].append(i)
                pick[i,j]=pick[j,i]=min(common)
    mate=perfect_matching(graph)
    if mate is None:
        return
    return [T[pick[i,mate[i]]] for i,T in enumerate(tables)]


def trial(M,y,force=False):
    R=realize({a^b for T in M for a,b in combinations(T,2)},force)
    if R is None:
        return "outside",None,[]
    image,E=R
    T=[origin(X,E) for X in M]
    if None in T:
        return "outside",None,[]
    goal=image(reduce(xor,(min(X) for X in M),y))
    if goal is None:
        return "empty",None,["span"]
    shifts=[next(k for k,v in t.items() if v==min(X)) for t,X in zip(T,M)]
    d=reduce(xor,shifts,goal)
    a=assign(T,d)
    if a is None:
        return "empty",None,[goal,d]
    assert reduce(xor,a,0)==y
    return "verified",a,[goal,d]


def moving(M):
    """Return one actual period, if any, with the menu that can absorb it."""
    for i,X in enumerate(M):
        a=min(X)
        for b in sorted(X):
            if a!=b and all(x^a^b in X for x in X):
                return i,a^b


def select(menus,y,force=False):
    """Quotient one available translation at a time, and undo at the end."""
    old=[set(X) for X in menus]
    if any(not X for X in old):
        return "empty",None,["no entry"]
    M=old
    goal=y
    undo=[]
    while (item:=moving(M)) is not None:
        i,p=item
        def reduce_bit(z):
            return min(z,z^p)
        J=[{reduce_bit(z):z for z in sorted(X)} for X in M]
        undo.append((i,p,J,goal))
        M=[set(T) for T in J]
        goal=reduce_bit(goal)
    indices=[i for i,X in enumerate(M) if len(X)>1]
    single=[min(X) if len(X)==1 else 0 for X in M]
    goal=reduce(xor,single,goal)
    log=[("periods",len(undo)),("active",len(indices))]
    if indices:
        status,entries,trace=trial([M[i] for i in indices],goal,force)
        log.append(("target",*trace))
        if status!="verified":
            return status,None,log
        for i,a in zip(indices,entries):
            single[i]=a
    elif goal:
        return "empty",None,log
    out=single
    for i,p,J,d in reversed(undo):
        out=[T[a] for T,a in zip(J,out)]
        residue=reduce(xor,out,d)
        assert residue==0 or residue==p
        out[i]^=residue
    assert reduce(xor,out,0)==y and all(v in X for v,X in zip(out,old))
    return "verified",out,log


def solve(n,F,force=False):
    F=list(map(set,F))
    result=choices(n,F)
    if result is None:
        return "outside",None,[]
    menus,y,back=result
    if back is None:
        return "empty",None,[("local",)]
    status,out,log=select(menus,y,force)
    if out is None:
        return status,None,log
    w=back(sum(T[v] for T,v in zip(menus,out)))
    assert w is not None and not values(F,w)
    return "verified",w,log


def read(rows,force=False):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if not parsed:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,w,log=solve(n,F,force)
    if w is None:
        return status,None,log
    word=expand(w)
    assert set(word)=={abs(a) for c in rows for a in c}
    assert all(any(word[abs(a)]==int(a>0) for a in c) for c in rows)
    return "verified",word,log
