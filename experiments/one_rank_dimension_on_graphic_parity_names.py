"""Order recognition at loss at most one, for graphic rank or parallel paths.

Items have two quadratic names.  The binary vectors retain the lower
coefficients.  An unsuccessful order test does not refute the equations.
"""
from collections import defaultdict
from itertools import combinations
from exact_parity_parts_by_repeated_row_lifts import (
    labels, rank, factors, union, price, projection, raw,
)
from obtaining_exact_parity_parts_at_one_lost_dimension import pair_lift


def columns(n,H):
    links=raw.links(n,H)
    if links is None:
        raise ValueError("paired list required")
    gates=[]
    for i,arms in links.items():
        for b,T in enumerate(arms):
            for f in T:
                u,v=[1<<j for j in raw.bits(f>>1)]
                gates.append((i,b,u,v,f&1))
    V=[raw.multiply(n,2*i+1-b,2*(u|v)+e) for i,b,u,v,e in gates]
    return V,[labels(g) for g in gates]


def pair_cut(L,d):
    names=sorted(union(L,range(len(L))))
    if len(names)>2*d-2:
        return None
    for x,y in combinations(names,2):
        # The direct edge (if present) is a zero-size option by itself.
        parent={v:v for v in names if v!=x and v!=y}
        def root(i):
            while parent[i]!=i:
                parent[i]=parent[parent[i]]
                i=parent[i]
            return i
        blocks=defaultdict(list)
        for S in L:
            if x not in S and y not in S:
                u,v=S
                parent[root(v)]=root(u)
        for j,S in enumerate(L):
            tail=S-{x,y}
            a=root(next(iter(tail))) if tail else None
            blocks[a].append(j)
        states={(0,0,0):((),())}
        total=0
        for C in blocks.values():
            touched=union(L,C)
            flags=int(x in touched)+2*int(y in touched)
            size=len(touched-{x,y})
            total+=size
            nxt={}
            for (a,p,q),(I,J) in states.items():
                if a+size<=d-2:
                    nxt[a+size,p|flags,q]=(I+tuple(C),J)
                if total-a<=d-2:
                    nxt[a,p,q|flags]=(I,J+tuple(C))
            states=nxt
        for (a,p,q),assignment in states.items():
            if p==q==3:
                return assignment
    return None


def graphic(V,L,d):
    """Return one partition, or None. Input is a parity product list."""
    M=projection(L)
    if rank(V)!=rank(M) or rank([(v<<(2*len(L)))|m for v,m in zip(V,M)])!=rank(V):
        raise ValueError("positive affine rank")
    parts=factors(V)
    large=[C for C in parts if len(union(L,C))>d]
    if not large:
        return parts
    if len(large)>1:
        return None
    C=large[0]
    vectors=[V[i] for i in C]
    names=[L[i] for i in C]
    split=pair_lift(vectors,names,d) or pair_cut(names,d)
    if not split:
        return None
    ans=[P for P in parts if P!=C]+[tuple(C[j] for j in Q) for Q in split]
    order,lost=price(V,L,ans)
    assert order<=d and lost<=1
    return ans


def paths(V):
    """Check directly that dependencies are even unions of whole paths."""
    A=raw.Span(V)
    classes=defaultdict(list)
    for j in range(len(V)):
        tag=sum(((w>>j)&1)<<i for i,w in enumerate(A.null))
        classes[tag].append(j)
    if len(classes)<3 or 0 in classes or len(A.null)!=len(classes)-1:
        raise ValueError("not parallel paths")
    for i in range(len(A.null)):
        if sum(a>>i&1 for a in classes)%2:
            raise ValueError("odd relation on paths")
    return list(classes.values())


def via_line(V,L,d):
    """Use the path sum in the earlier two-part quotient and try whole paths.

    Intended for the cap below every union of all but one path.
    """
    P=paths(V)
    if any(len(union(L,[j for C in P if C!=D for j in C]))<=d for D in P):
        raise ValueError("cap may allow partial paths")
    from functools import reduce
    from operator import xor
    z,={reduce(xor,(V[i] for i in C)) for C in P}
    assert z
    pivot=z&-z
    Q=factors([v^z if v&pivot else v for v in V])
    assert sorted(map(tuple,P))==sorted(Q)
    # Keep one assignment per pair of name unions, as in two_parts.
    states={(frozenset(),frozenset()):((),())}
    for C in Q:
        names=union(L,C)
        nxt={}
        for (a,b),(I,J) in states.items():
            if len(a|names)<=d:
                nxt[a|names,b]=(I+C,J)
            if len(b|names)<=d:
                nxt[a,b|names]=(I,J+C)
        states=nxt
    if not states:
        return None
    ans=next(iter(states.values()))
    assert price(V,L,ans)==(max(len(union(L,C)) for C in ans),1)
    return ans
