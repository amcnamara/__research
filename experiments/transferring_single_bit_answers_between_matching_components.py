"""Two marks above projected menus. Component compression works for any width.

The input graph is explicit, with occurrences numbered even on parallel edges.
Supply a correct parity matching oracle or use the earlier bounded checker.
"""
from functools import reduce
from operator import xor
from random import SystemRandom

from recovering_a_hidden_parity_above_graphic_menu_differences import bounded
from retaining_both_marks_on_projected_choice_menus import ordinary
from selecting_two_independent_families_of_hidden_triple_factors import (
    common,solver,transpose)


class Partial(dict):
    # An unreported label never certifies infeasibility.
    complete=False


def components(n,E):
    adj=[[] for _ in range(n)]
    for j,(a,b,c) in enumerate(E):
        adj[a].append((b,j))
        adj[b].append((a,j))
    used=set()
    for k in range(n):
        if k in used:
            continue
        Q=[k]
        used.add(k)
        edges=[]
        for u in Q:
            for v,j in adj[u]:
                if u<v:
                    edges.append(j)
                if v not in used:
                    used.add(v)
                    Q.append(v)
        idx={u:i for i,u in enumerate(Q)}
        yield len(Q),[(idx[E[j][0]],idx[E[j][1]],E[j][2]) for j in edges],edges


def affine(n,E,h,cpm):
    """Origin plus witnessed affinely independent changes. At most h calls."""
    init=ordinary(n,[(u,v,0) for u,v,_ in E])
    if not init:
        return
    def mark(mat):
        return reduce(xor,(E[j][2] for j in mat),0)
    origin=mark(init[0])
    changes={}
    checked=[]
    while True:
        tests=solver(transpose(h,list(changes)))[1]
        in_span=solver(checked)[0]
        y=next((a for a in tests if in_span(a) is None),None)
        if y is None:
            return origin,init[0],changes
        want=1^((origin&y).bit_count()&1)
        graph=[(u,v,(c&y).bit_count()&1) for u,v,c in E]
        reply=cpm(n,graph)
        if reply is None or not getattr(reply,"complete",True):
            raise OverflowError
        if want not in reply:
            checked.append(y)
            continue
        m=reply[want]
        delta=mark(m)^origin
        assert (delta&y).bit_count()&1
        changes[delta]=m


def compress(families):
    """Partition and linear matroid intersection. Return a saturated subfamily.

    families[i] maps each independent label change to a replacement matching.
    The remaining pieces all have representatives in a maximum transversal.
    """
    elements=[(i,d) for i,L in enumerate(families) for d in L]
    I,paths=common([1<<i for i,d in elements],[d for i,d in elements])
    group=[elements[j] for j in I]
    express=solver([d for _,d in group])[0]
    todo=sorted(set(range(len(families)))-{i for i,d in group})
    reach=set(todo)
    for i in todo:
        for d in families[i]:
            mask=express(d)
            assert mask is not None
            for k,(j,_) in enumerate(group):
                if (mask>>k)&1 and j not in reach:
                    todo.append(j)
                    reach.add(j)
    inside=[(i,d) for i,d in group if i in reach]
    outside=[i for i,d in group if i not in reach]
    return inside,outside,paths,group


def reduce_graph(n,E,h,cpm=bounded):
    """For any number h of bits. Polynomial given deterministic one-bit CPM."""
    assert all(c>=0 and c.bit_length()<=h for _,_,c in E)
    shift=0
    data=[]
    for count,G,index in components(n,E):
        ans=affine(count,G,h,cpm)
        if ans is None:
            return
        b,M,options=ans
        shift^=b
        lift=lambda m:tuple(index[j] for j in m)
        data.append((lift(M),{d:lift(L) for d,L in options.items()}))
    families=[x[1] for x in data]
    inside,outside,paths,group=compress(families)
    # With a full transversal all components can be retained.
    V=[d for L in families for d in L]
    rank=len(V)-len(solver(V)[1])
    if rank==len(inside)+len(outside):
        inside=group
        outside=[]
    picked=dict(inside)
    encode=solver(list(picked.values()))[0]
    def lift(y,replacements=None):
        replacements=replacements or {}
        x=y^shift
        for i,m in replacements.items():
            assert i in outside
            x^=reduce(xor,(E[j][2] for j in (*data[i][0],*m)),0)
        mask=encode(x)
        if mask is None:
            return
        choices=dict(replacements)
        for k,(i,d) in enumerate(picked.items()):
            if (mask>>k)&1:
                choices[i]=data[i][1][d]
        m=tuple(j for i,(m,_) in enumerate(data) for j in choices.get(i,m))
        assert sorted(v for j in m for v in E[j][:2])==list(range(n))
        assert reduce(xor,(E[j][2] for j in m),0)==y
        return m
    return lift,shift,picked,outside,rank,paths


def single_bit(n,E,*,cpm=bounded,trace=None):
    """Two-bit backend. A lone varying plane is allowed to decline."""
    try:
        solved=reduce_graph(n,E,2,cpm)
    except OverflowError:
        return None
    if solved is None:
        return {}
    lift,shift,picked,outside,rank,paths=solved
    if trace is not None:
        trace.append((rank,len(picked),len(outside),paths))
    if outside:
        assert len(outside)==1 and rank==2
        return None
    return {i:m for i in range(4) if (m:=lift(i)) is not None}


def prime(N):
    p=N+1
    while True:
        d=2
        while d*d<=p and p%d:
            d+=1
        if d*d>p:
            return p
        p+=1


def pf(A,p):
    n=len(A)
    out=1
    for i in range(0,n,2):
        j=next((s for s in range(i+1,n) if A[i][s]),None)
        if j is None:
            return 0
        if j!=i+1:
            A[i+1],A[j]=A[j],A[i+1]
            for r in A:
                r[i+1],r[j]=r[j],r[i+1]
            out=-out
        pivot=A[i][i+1]
        out=out*pivot%p
        inv=pow(pivot,-1,p)
        for j in range(i+2,n):
            a=A[i][j]
            b=A[i+1][j]
            if a or b:
                for k in range(j+1,n):
                    A[j][k]=(A[j][k]+(b*A[i][k]-a*A[i+1][k])*inv)%p
                    A[k][j]=(-A[j][k])%p
    return out


def sample(n,E,*,rng=None,weights=None):
    """One random tape, four signed Pfaffians per residual vertex set."""
    if n%2:
        return {}
    bits=max(4,(8*n-1).bit_length())
    p=prime(1<<bits)
    if weights is None:
        rng=SystemRandom() if rng is None else rng
        weights=[rng.getrandbits(bits) for _ in E]
    assert len(weights)==len(E)
    def weight(vertices,want):
        d=len(vertices)
        ids={v:j for j,v in enumerate(vertices)}
        out=0
        for chi in range(4):
            A=[[0]*d for _ in vertices]
            for (u,v,c),r in zip(E,weights):
                if u in ids and v in ids:
                    i,j=ids[u],ids[v]
                    x=-r if (c&chi).bit_count()&1 else r
                    A[i][j]=(A[i][j]+x)%p
                    A[j][i]=(-A[i][j])%p
            b=pf(A,p)
            out+=(-b if (chi&want).bit_count()&1 else b)
        return out%p
    ans=Partial()
    for goal in range(4):
        V=list(range(n))
        if not weight(V,goal):
            continue
        target=goal
        M=[]
        while V:
            for j,(u,v,c) in enumerate(E):
                if V[0] in (u,v) and u in V and v in V and weights[j]%p:
                    W=[x for x in V if x not in (u,v)]
                    if weight(W,target^c):
                        V=W
                        M.append(j)
                        target^=c
                        break
            else:
                raise AssertionError("nonzero Pfaffian expansion")
        assert target==0
        ans[goal]=tuple(M)
    return ans
