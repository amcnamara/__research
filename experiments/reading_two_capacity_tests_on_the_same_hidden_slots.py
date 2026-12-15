"""One paired choice or a spare per slot, from the affine syndrome alone."""
from functools import reduce
from itertools import combinations
from operator import xor

import networkx as nx

from matching_nonrooted_menus_by_their_graphic_differences import (
    acquire,choices,realize,solver,values)


def bits(x):
    while x:
        yield x&-x
        x&=x-1


def spare(M):
    pairs={}
    active=set()
    for a,b in combinations(sorted(M),2):
        d=a^b
        if d in pairs:
            active.update((a,b,*pairs[d]))
        else:
            pairs[d]=(a,b)
    return M-active


def check_graph(T,D):
    """Check every incidence rectangle in the proposed coordinates."""
    G=nx.Graph()
    for e in D.values():
        G.add_edge(*bits(e))
    if not nx.is_bipartite(G):
        return
    side=nx.bipartite.color(G)
    X=[]
    for R in T:
        U={i for a in R for i in bits(D[a])}
        P,Q=({i for i in U if side[i]==b} for b in (0,1))
        if not P or not Q or len(P)*len(Q)!=len(R):
            return
        X.append((P,Q))
    return X


def drawings(D,y,flip):
    """Try the displayed graph, then one twist for a simpler cut if requested."""
    yield D,y
    if not flip:
        return
    G=nx.Graph([tuple(bits(z)) for z in D.values()])
    # Fast path only. Completeness of the weighted case needs no twists.
    for a,b in combinations(sorted(G),2):
        H=G.copy()
        H.remove_nodes_from([a,b])
        parts=list(nx.connected_components(H))
        if len(parts)<2:
            continue
        for C in parts:
            z=sum(C)
            E={v:e^(a|b) if e&z and e&(a|b) else e for v,e in D.items()}
            if E==D:
                continue
            # Linear on columns, inverse itself, since z misses a,b.
            w=y^(a|b) if (z&y).bit_count()%2 else y
            yield E,w


def separate(X,L,R):
    """Full equal demand. A cut charges double only where both shores reach."""
    n=len(X)
    net=nx.DiGraph()
    s,t=-1,-2
    for x in sorted(L):
        net.add_edge(s,x,capacity=1)
    for y in sorted(R):
        net.add_edge(y,t,capacity=1)
    for i,(P,Q) in enumerate(X):
        net.add_edge((i,0),(i,1),capacity=1)
        for x in sorted(P&L):
            net.add_edge(x,(i,0),capacity=n+1)
        for y in sorted(Q&R):
            net.add_edge((i,1),y,capacity=n+1)
    d,f=nx.maximum_flow(net,s,t,flow_func=nx.algorithms.flow.edmonds_karp)
    if d==len(L):
        out={}
        for x in L:
            for (i,_),used in f[x].items():
                if used:
                    y,=[y for y,k in f[i,1].items() if k]
                    out[i]=x|y
        return out,None
    _,(U,V)=nx.minimum_cut(net,s,t,flow_func=nx.algorithms.flow.edmonds_karp)
    A,B=L&U,R&V
    I=[i for i,(P,Q) in enumerate(X) if P&A and Q&B]
    assert len(A)+len(B)-len(I)==len(L)+len(R)-d
    return None,("capacity",sorted(A),sorted(B),I)


def minimum(X,goal):
    """Minimum active count via a maximum cardinality, maximum idle matching."""
    G=nx.Graph()
    H=[S for Z in X for S in Z]
    m=len(H)
    G.add_nodes_from(range(m))
    want=set(bits(goal))
    G.add_nodes_from(-i for i in want)
    for a,U in enumerate(H):
        for i in sorted(U&want):
            G.add_edge(a,-i,label=i,weight=0)
        for b in range(a):
            if a//2==b//2:
                G.add_edge(a,b,label=0,weight=1)
            elif U&H[b]:
                G.add_edge(a,b,label=min(U&H[b]),weight=0)
    J=nx.max_weight_matching(G,maxcardinality=True)
    if 2*len(J)!=len(G):
        return
    selected=[0]*m
    for a,b in J:
        for i in (a,b):
            if i>=0:
                selected[i]=G[a][b]["label"]
    return {i:u|v for i,(u,v) in enumerate(zip(selected[::2],selected[1::2])) if u}


def select(menus,target,*,flip=False,flow=True):
    M=list(map(set,menus))
    if not all(M):
        return "empty",None,["local"]
    if not M:
        return ("empty",None,["constant"]) if target else ("verified",[],[])
    n=len(M)
    A=list(map(spare,M))
    if not all(A):
        return "outside",None,["no spares"]
    B={x^min(A[0]) for x in A[0]}
    offsets=[]
    for U in A:
        z=[a for a in U if {a^x for x in U}==B]
        if len(z)!=1:
            return "outside",None,["alignment"]
        offsets.append(z[0])
    T=[{a^z for a in U-S} for U,S,z in zip(M,A,offsets)]
    D=sorted(set().union(*T))
    C=sorted(B-{0})
    if not all(T) or 0 in D:
        return "outside",None,["shape"]
    pre,rel=solver(C+D)
    mask=(1<<len(C))-1
    if any(w&mask for w in rel):
        return "outside",None,["spare dependence"]
    v=pre(reduce(xor,offsets,target))
    if v is None:
        return "empty",None,["span"]
    J=[x for j,x in enumerate(C) if v>>j&1]
    w=reduce(xor,(x for j,x in enumerate(D) if v>>(j+len(C))&1),0)
    data=realize(D)
    if data is None:
        return "outside",None,["graphic"]
    image,edges=data
    y=image(w)
    Z=check_graph(T,edges)
    if Z is None:
        return "outside",None,["biclique"]
    # Parity of the number of active slots is fixed by the bipartition.
    p=sum(bool(y&i) for i in set.union(*(P for P,Q in Z)))%2
    J.extend([0]*((n-len(J)-p)%2))
    k=n-len(J)
    log=[("budget",n,k,offsets,J)]
    if k<0:
        return "empty",None,log
    for j,(E,g) in enumerate(drawings(edges,y,flip and flow)):
        X=check_graph(T,E)
        if X is None:
            continue
        L,R=(set(i for i in set.union(*(Y[c] for Y in X)) if g&i) for c in (0,1))
        if not j:
            log.append(("counts",len(L),len(R)))
        if flow and len(L)==len(R)==k and k:
            log.append(("flow",j,E,g))
            chosen,cut=separate(X,L,R)
            if chosen is None:
                return "empty",None,log+[cut]
            break
    else:
        E=edges
        chosen=minimum(Z,y)
        log.append(("minimum",None if chosen is None else len(chosen)))
        if chosen is None or len(chosen)>k:
            return "empty",None,log
    J=J+[0]*(k-len(chosen))
    assert (k-len(chosen))%2==0
    back={e:a for a,e in E.items()}
    word=[z^(back[chosen[i]] if i in chosen else J.pop()) for i,z in enumerate(offsets)]
    assert not J and all(a in U for a,U in zip(word,M)) and reduce(xor,word,0)==target
    return "verified",word,log


def solve(n,F,**options):
    F=list(map(set,F))
    state=choices(n,F)
    if state is None:
        return "outside",None,[]
    M,y,back=state
    if back is None:
        return "empty",None,["local"]
    st,t,log=select(M,y,**options)
    if t is None:
        return st,None,log
    x=back(sum(S[v] for S,v in zip(M,t)))
    assert x is not None and not values(F,x)
    return st,x,log


def read(rows,**options):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if not parsed:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    st,x,log=solve(n,F,**options)
    if x is None:
        return st,None,log
    W=expand(x)
    assert set(W)=={abs(l) for c in rows for l in c}
    assert all(any(W[abs(a)]==int(a>0) for a in c) for c in rows)
    return st,W,log
