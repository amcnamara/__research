"""Recognize order d and loss <=1 with at most one affine direction.

A factor is coloured red or blue. Its entire set of quadratic names pays
once on that side, even if an adjacent factor has the same colour.
All costs are checked again before the quotient, with the original names.
"""
from itertools import combinations
from one_rank_dimension_on_graphic_parity_names import (
    columns, rank, union, price, factors, raw, pair_lift, graphic,
)


def representation(V,L):
    """Keep the incidence rows and one independent original coefficient."""
    labels=sorted(union(L,range(len(V))))
    ix={a:2<<j for j,a in enumerate(labels)}
    M=[sum(ix[a] for a in edge) for edge in L]
    r=rank(V)
    Q=raw.Span(M)
    e=r-len(Q.basis)
    if e not in (0,1):
        raise ValueError("affine rank exceeds one")
    if rank([(x<<(len(ix)+1))|m for x,m in zip(V,M)])!=r:
        raise ValueError("the labels do not project from the vector list")
    if e==0:
        return M,ix,e
    for v in Q.null:
        y=0
        for i in raw.bits(v):
            y^=V[i]
        if y:
            W=[a+int(bool(b&(y&-y))) for a,b in zip(M,V)]
            assert rank(W)==r
            return W,ix,e
    raise AssertionError("missing affine direction")


def incidence(names,fixed):
    """Edges between adjacent factors and names. Precoloured factors omitted."""
    adj={}
    for j,Y in enumerate(names):
        if j in fixed:
            continue
        adj[j]=[~a for a in Y]
        for a in Y:
            adj.setdefault(~a,[]).append(j)
    # Include a name touched only by precoloured factors as a one-node tree.
    for j in fixed:
        for a in names[j]:
            adj.setdefault(~a,[])
    return adj


def forest(adj):
    parent={}
    order=[]
    for j in adj:
        if j in parent:
            continue
        parent[j]=None
        layer=[j]
        for a in layer:
            for b in adj[a]:
                if b==parent[a]:
                    continue
                if b in parent:
                    return None
                parent[b]=a
                layer.append(b)
        order.extend(layer)
    return parent,order


def joined(A,B,kind,d):
    """Close a child name only when all incident colours are known."""
    C={}
    for (c,r,b),word in A.items():
        for (s,i,j),other in B.items():
            if kind=='factor':
                # child is a name whose parent factor has colour c
                both=c|s
                x=r+i+bool(both&1)
                y=b+j+bool(both&2)
                t=c
            else:
                x,y=r+i,b+j
                t=c|s if kind=='name' else 0
            if x<=d and y<=d:
                C[t,x,y]=word|other
    return C


def colour(names,d,fixed,adj,tree):
    """Colour the incidence forest with a fixed dictionary outside it."""
    if d<0:
        return None
    touches={}
    mask=0
    for j,c in fixed.items():
        if c==1:
            mask|=1<<j
        for a in names[j]:
            touches[~a]=touches.get(~a,0)|c
    final={(0,0,0):mask}
    parent,order=tree
    state={}
    for j in reversed(order):
        if j>=0:
            layer={(1,0,0):1<<j,(2,0,0):0}
        else:
            layer={(touches.get(j,0),0,0):0}
        for i in adj[j]:
            if parent[i]==j:
                layer=joined(layer,state.pop(i),'factor' if j>=0 else 'name',d)
        if not layer:
            return None
        if parent[j] is not None:
            state[j]=layer
        else:
            if j<0:
                layer=joined({(0,0,0):0},layer,'factor',d)
            final=joined(final,layer,'root',d)
    return next(iter(final.values()),None)


def quotient(V,L,z,omit,d,log):
    pivot=z&-z
    parts=factors([v^z if v&pivot else v for v in V])
    sub=[union(L,C)-omit for C in parts]
    d-=len(omit)
    if len(parts)<2 or any(len(P)>d for P in sub):
        return None
    # If needed, fix one exceptional block red by interchanging sides.
    for b in (None,*range(len(parts))):
        fixed={} if b is None else {b:1}
        adj=incidence(sub,fixed)
        tree=forest(adj)
        if tree is None:
            continue
        if b is not None:
            log['fixed']+=1
        mask=colour(sub,d,fixed,adj,tree)
        if mask is None:
            return None
        return [tuple(i for j,C in enumerate(parts) if mask>>j&1==side for i in C)
                for side in (1,0)]
    raise AssertionError("more than one exceptional quotient factor")


def candidates(W,ix):
    A=raw.Span(W)
    yield 1,set()
    for i,j in combinations(ix,2):
        for e in (0,1):
            z=ix[i]|ix[j]|e
            if not A.residue(z):
                yield z,{i,j}


def recognize(V,L,d,log=None):
    if len(V)!=len(L) or not all(V) or any(len(e)!=2 for e in L) or d<0:
        raise ValueError("nonzero paired columns and nonnegative cap required")
    if log is None:
        log={}
    log.update(route="reject",lines=0,fixed=0)
    if d<2 and V:
        return None
    parts=factors(V)
    large=[C for C in parts if len(union(L,C))>d]
    if not large:
        log["route"]="direct"
        return parts
    if len(large)>1:
        return None
    C,=large
    U=[V[i] for i in C]
    R=[L[i] for i in C]
    W,ix,e=representation(U,R)
    if not e:
        sol=graphic(U,R,d)
        route="graphic"
    else:
        sol=pair_lift(W,R,d)
        route="pair"
        if sol is None and len(ix)<=2*d:
            for z,names in candidates(W,ix):
                log['lines']+=1
                sol=quotient(W,R,z,names,d,log)
                if sol is not None:
                    route='affine' if not names else 'projected'
                    break
    if sol is None:
        return None
    result=[P for P in parts if P!=C]+[tuple(C[j] for j in B) for B in sol]
    assert all(result)
    a,b=price(V,L,result)
    assert a<=d and b==1
    log["route"]=route
    return result


def public(N,rows,d):
    """A certificate for the first successful eligible old reading."""
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            V,L=columns(r.chart.n,raw.corner_list(r))
            A=recognize(V,L,d)
        except ValueError:
            continue
        if A is not None:
            return r,A
    return None
