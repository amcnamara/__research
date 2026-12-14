"""A decision-to-search reduction for one hidden parity on graphic differences.

Pass even_cycle(D) on a list of distinct nonzero binary columns to use the
general acquisition. The executable shortcut tries shared sums directly.
The matching backend may likewise be supplied or use the bounded checker.
"""
from collections import Counter
from functools import lru_cache,reduce
from itertools import combinations
from operator import xor

from matching_nonrooted_menus_by_their_graphic_differences import (
    acquire,choices,realize,select,solver,values)


def short(D):
    weight=Counter(a^b for a,b in combinations(D,2))
    weight.update(D)
    return [p for p,_ in weight.most_common()]


def complete(D,even_cycle):
    """Missing columns are queried only as single extensions, never by label."""
    D=set(D)
    if not even_cycle(sorted(D)):
        return
    r=len(D)-len(solver(sorted(D))[1])
    while True:
        assert len(D)<=1+r*(r+1)
        for z in sorted({x^y for x,y in combinations(D,2)}-D):
            if even_cycle(sorted(D|{z})):
                D.add(z)
                break
        else:
            return sorted(D)


def project(x,p):
    return min(x,x^p)


def acquire_line(D,even_cycle=None,quick=True):
    """Only the direction and a graphic realization on the original data survive."""
    D=sorted(D)
    if quick:
        result=realize(D)
        if result is not None:
            return 0,result,"graphic"
        for i,p in enumerate(short(D)):
            result=realize({project(x,p) for x in D}-{0})
            if result is not None:
                return p,result,("short",i+1)
    if even_cycle is not None:
        full=complete(D,even_cycle)
        for p in full or ():
            result=realize({project(x,p) for x in D}-{0})
            if result is not None:
                return p,result,("completed",len(full))


def bounded(n,edges,cap=18):
    """Exact correct-parity matching on small connected components.

    Each edge has its own index, even on parallel pairs.
    Return a dict mapping each attained parity to a list of matched indices.
    Return None on overflow. The public polynomial theorem uses CPM instead.
    """
    G=[[] for _ in range(n)]
    for e,(a,b,color) in enumerate(edges):
        G[a].append((b,e,color))
        G[b].append((a,e,color))
    @lru_cache(None)
    def visit(mask):
        if not mask:
            return {0:()}
        bit=mask & -mask
        out={}
        for v,e,c in G[bit.bit_length()-1]:
            if mask>>v&1:
                for h,L in visit(mask^bit^(1<<v)).items():
                    out[c^h]=(e,)+L
        return out
    result={0:()}
    left=set(range(n))
    while left:
        u=left.pop()
        todo=[u]
        mask=1<<u
        while todo:
            for v,_,_ in G[todo.pop()]:
                if v in left:
                    left.remove(v)
                    todo.append(v)
                    mask|=1<<v
        if mask.bit_count()>cap:
            return
        local=visit(mask)
        result={a^b:L+R for a,L in result.items() for b,R in local.items()}
    return result


def chart(D,render):
    """Separate matroid components even if the original graph shares vertices."""
    pre,relations=solver(D)
    block=list(range(len(D)))
    for rel in relations:
        indices={block[j] for j in range(len(D)) if rel>>j&1}
        block=[min(indices) if x in indices else x for x in block]
    rename={}
    labels=[]
    for i,x in enumerate(D):
        u=render(x)
        assert u.bit_count()==2
        labels.append(sum(1<<rename.setdefault((block[i],b),len(rename))
                          for b in range(u.bit_length()) if u>>b&1))
    def image(x):
        return reduce(xor,(a for i,a in enumerate(labels) if pre(x)>>i&1),0)
    assert all(image(x)==v for x,v in zip(D,labels))
    return image


def network(images,target,p):
    # images[i][s] is an original *difference* whose projected incidence is s.
    pos=p.bit_length()-1
    ports=[]
    E=[]
    def slot(offer=None):
        ports.append(offer or {})
        return len(ports)-1
    def edge(u,v,*items):
        E.append((u,v,reduce(xor,(x>>pos&1 for i,x in items),0),items))
    log=Counter()
    for i,T in enumerate(images):
        if len(T)==1:
            edge(slot(),slot(),(i,0))
            log["fixed"]+=1
            continue
        nonzero=set(T)-{0}
        r=reduce(int.__and__,nonzero)
        if r:
            h=r&-r
            target^=h
            slot({s^h:((i,v),) for s,v in T.items()})
            log["stars"]+=1
        else:
            mask=reduce(int.__or__,nonzero)
            assert len(nonzero)==3 and mask.bit_count()==3
            terminal={b:slot({b:()}) for b in (1<<j for j in range(mask.bit_length()))
                      if b&mask}
            d=slot()
            for b,w in terminal.items():
                other=[u for a,u in terminal.items() if a!=b]
                # The zero bucket is represented by (i,0); a complete internal
                # pair of edges cancels the pair value and selects zero.
                a=T[mask^b]
                edge(d,w,(i,a))
                edge(*other,(i,a))
            log["squares"]+=1
    for j in range(target.bit_length()):
        if target>>j&1:
            slot({1<<j:()})
    for a,b in combinations(range(len(ports)),2):
        for v in sorted(ports[a].keys() & ports[b].keys()):
            edge(a,b,*ports[a][v],*ports[b][v])
    return len(ports),E,dict(log)


def parity_problem(A,y,p,realization,backend=bounded):
    """A contains zero-anchored sets, so their zero images always have a lift."""
    project_all=[{project(x,p):x for x in sorted(T,reverse=True)} for T in A]
    target=project(y,p)
    for i,(X,T) in enumerate(zip(A,project_all)):
        for e,x in T.items():
            if x^p not in X:
                continue
            # A duplicated entry can correct either parity if usable at all.
            trial=[{e} if j==i else set(Y) for j,Y in enumerate(project_all)]
            status,out,_=select(trial,target)
            if status=="outside":
                return status,None,[]
            if out is not None:
                m=[Z[v] for Z,v in zip(project_all,out)]
                m[i]^=reduce(xor,m,y)
                assert m[i] in X
                return "verified",m,[("duplicate",i)]
    image=chart(sorted({x^z for T in project_all
                        for x,z in combinations(T,2)}),realization[0])
    A1=[{image(x):w for x,w in T.items()} for T in project_all]
    N,E,log=network(A1,image(target),p)
    want=y>>(p.bit_length()-1)&1
    result=backend(N,[e[:3] for e in E])
    trace=[log,("CPM",N,len(E),want,None if result is None else sorted(result))]
    if result is None:
        return "outside",None,trace
    if want not in result:
        return "empty",None,trace
    out=[0]*len(A)
    used=[]
    for index in result[want]:
        a,b,c,changes=E[index]
        used.extend([a,b])
        for j,x in changes:
            out[j]^=x
    assert sorted(used)==list(range(N))
    return "verified",out,trace


def one(M,y,*,even_cycle=None,quick=True,backend=bounded):
    if any(not X for X in M):
        return "empty",None,[]
    base=[min(X) for X in M]
    A=[{x^a for x in T} for T,a in zip(M,base)]
    t=reduce(xor,base,y)
    D=sorted({x^z for T in A for x,z in combinations(T,2)})
    if solver(D)[0](t) is None:
        return "empty",None,["span"]
    if not D:
        return "verified",base,["constant"]
    acquired=acquire_line(D,even_cycle,quick)
    if acquired is None:
        return "outside",None,[]
    p,R,why=acquired
    if p==0:
        return select(M,y)
    status,out,log=parity_problem(A,t,p,R,backend)
    if out is not None:
        out=[x^a for x,a in zip(out,base)]
        assert reduce(xor,out,0)==y and all(x in T for x,T in zip(out,M))
    return status,out,[(why,p)]+log


def solve(n,F,**kw):
    F=list(map(set,F))
    result=choices(n,F)
    if result is None:
        return "outside",None,[]
    M,y,back=result
    if back is None:
        return "empty",None,[("local",)]
    status,out,trace=one(M,y,**kw)
    if out is None:
        return status,None,trace
    w=back(sum(T[a] for T,a in zip(M,out)))
    assert w is not None and not values(F,w)
    return "verified",w,trace


def read(rows,**kw):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if not parsed:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,x,trace=solve(n,F,**kw)
    if x is None:
        return status,None,trace
    word=expand(x)
    assert set(word)=={abs(a) for c in rows for a in c}
    assert all(any(word[abs(a)]==int(a>0) for a in c) for c in rows)
    return "verified",word,trace
