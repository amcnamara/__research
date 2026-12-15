"""Exact order at loss one, exponential only in the incidence kernel rank.

The lines are found without a label guess. A line is a nonzero vector
of the given full span, and its name projection is tracked separately.
"""
from itertools import product
from one_affine_direction_in_the_physical_order_test import (
    incidence, forest, colour, rank, union, price, raw, pair_lift, factors, columns,
)
from exact_parity_parts_by_repeated_row_lifts import projection, coordinates


def lines(V,L,extra=True):
    """Reachability after one crossing and at most one extra seed."""
    W=coordinates(V)
    outside=[i for i,v in enumerate(W) if v!=1<<i]
    seen=set()
    for q in outside:
        T=W[q]
        for p in raw.bits(T):
            S={e for e in outside if W[e]>>p&1}
            reach=[1<<j for j in range(len(V))]
            for c in outside:
                reach[c]|=W[c]
                for b in raw.bits(W[c]^(T if c in S else 0)):
                    reach[b]|=1<<c
            for j,via in enumerate(reach):
                for k,x in enumerate(reach):
                    if x>>j&1:
                        reach[k]|=via
            for seed in ([p,*sorted(S)] if extra else [p]):
                u=T&(reach[p]|reach[seed])
                if u in seen:
                    continue
                seen.add(u)
                z=0
                D=set()
                for b in raw.bits(u):
                    z^=V[b]
                    D.symmetric_difference_update(L[b])
                assert z and len(D)%2==0
                yield z,D


def surplus_factors(names,exceptional):
    """Add the factor endpoint of every non-tree edge."""
    adj=incidence(names,exceptional)
    parent={}
    added=set()
    for j in adj:
        if j in parent:
            continue
        parent[j]=None
        layer=[j]
        for a in layer:
            for b in adj[a]:
                if b not in parent:
                    parent[b]=a
                    layer.append(b)
                elif b!=parent[a] and a!=parent[b]:
                    added.add(max(a,b))
    return sorted(exceptional|added)


def split(V,L,M,r,d,z,D,log):
    pivot=z&-z
    W=[v^z if v&pivot else v for v in V]
    blocks=factors(W)
    if len(blocks)<2:
        return None
    names=[union(L,C) for C in blocks]
    assert all(D<=X for X in names)
    if max(map(len,names))>d:
        return None
    names=[X-D for X in names]
    A=V if D else W
    exceptional={j for j,C in enumerate(blocks)
                 if rank(A[i] for i in C)>rank(M[i] for i in C)}
    fixed=surplus_factors(names,exceptional)
    assert len(fixed)<=r-int(not D)
    adj=incidence(names,fixed)
    tree=forest(adj)
    assert tree is not None
    log['maxfixed']=max(log['maxfixed'],len(fixed))
    # Exchange the sides so that the first fixed factor, if any, is red.
    for choice in product((1,2),repeat=max(0,len(fixed)-1)):
        log['trials']+=1
        mask=colour(names,d-len(D),dict(zip(fixed,(1,*choice))),adj,tree)
        if mask is not None:
            log.update(route='projected' if D else 'pure',
                       width=len(D),fixed=len(fixed),exceptional=len(exceptional))
            return [tuple(i for j,C in enumerate(blocks) if mask>>j&1==b for i in C)
                    for b in (1,0)]
    return None


def charge(V,L):
    if len(V)!=len(L) or any(v<=0 for v in V):
        raise ValueError('expected full nonzero columns')
    if any(len(Y)!=2 or min(Y)<0 for Y in L):
        raise ValueError('a pair of nonnegative names per item required')
    M=projection(L)
    n=rank(V)
    if rank((v<<(2*len(L)))|m for v,m in zip(V,M))!=n:
        raise ValueError('name incidence must project from the vectors')
    return n-rank(M)


def recognize(V,L,d,log=None):
    if d<0:
        raise ValueError('negative cap')
    if log is None:
        log={}
    log.update(route='reject',lines=0,trials=0,maxfixed=0,rank=charge(V,L))
    if d<2 and V:
        return None
    parts=factors(V)
    large=[C for C in parts if len(union(L,C))>d]
    if not large:
        log['route']='direct'
        return parts
    if len(large)>1:
        return None
    C,=large
    U=[V[i] for i in C]
    R=[L[i] for i in C]
    answer=pair_lift(U,R,d)
    if answer is not None:
        log['route']='pair'
    elif len(union(L,C))<=2*d:
        M=projection(R)
        r=rank(U)-rank(M)
        assert r<=log['rank']
        for z,D in lines(U,R):
            log['lines']+=1
            if len(union(L,C))+len(D)>2*d:
                continue
            answer=split(U,R,M,r,d,z,D,log)
            if answer is not None:
                break
    if answer is None:
        return None
    result=[P for P in parts if P!=C]+[tuple(C[i] for i in A) for A in answer]
    assert all(result)
    w,b=price(V,L,result)
    assert w<=d and b==1
    return result


def public(N,rows,d,rmax):
    """Accept the first paired reading under the declared rank and order."""
    for view in raw.presentations(raw.recover(N,rows)):
        try:
            V,L=columns(view.chart.n,raw.corner_list(view))
        except ValueError:
            continue
        if charge(V,L)>rmax:
            continue
        P=recognize(V,L,d)
        if P is not None:
            return view,P
    return None
