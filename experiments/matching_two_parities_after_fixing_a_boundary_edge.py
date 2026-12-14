"""Read all two-bit sums when the *remaining* graph permits short switches.

An edge is (u,v,colour). Parallel occurrences have independent indices.
Use certified=True only under an external proof on the residual support.
The default verifies sufficient conditions. None never means infeasible.
"""
from collections import defaultdict
from functools import reduce
from itertools import combinations
from operator import xor

import networkx as nx

from matching_two_probes import matchings
from retaining_both_marks_on_projected_choice_menus import bounded,drop,ordinary


def outside(n,E,S):
    R={u:i for i,u in enumerate(sorted(set(range(n))-S))}
    ids=[i for i,(u,v,c) in enumerate(E) if u in R and v in R]
    return len(R),[(R[E[i][0]],R[E[i][1]],E[i][2]) for i in ids],ids


def base(n,E):
    return ordinary(n,[(u,v,0) for u,v,c in E]).get(0)


def total(E,J):
    return reduce(xor,(E[i][2] for i in J),0)


def bipartite_cpm(n,E,C):
    """Shortest odd closed walk after contracting a reference matching."""
    J=base(n,E)
    if J is None:
        return {}
    mark=total(E,J)
    M={u:i for i in J for u in E[i][:2]}
    adj=defaultdict(list)
    for i,(a,b,c) in enumerate(E):
        if C[a]:
            a,b=b,a
        u,v=M[a],M[b]
        adj[u].append((v,c^E[v][2],i))
    best=None
    for i in J:
        start,end=(i,0),(i,1)
        seen={start:None}
        todo=[start]
        for u,r in todo:
            if (u,r)==end:
                break
            for v,w,j in adj[u]:
                y=(v,r^w)
                if y not in seen:
                    seen[y]=((u,r),j)
                    todo.append(y)
        if end in seen:
            path=[]
            x=end
            while x!=start:
                z,j=seen[x]
                path.append((x[0],j))
                x=z
            if best is None or len(path)<len(best):
                best=path
    out={mark:J}
    if best is not None:
        replace=dict(best)
        assert len(replace)==len(best)
        K=[replace.get(i,i) for i in J]
        assert total(E,K)==mark^1
        out[mark^1]=K
    return out


def short_bipartite(G):
    """Check for an induced cycle of length at least six in a bipartite G."""
    for y,z in G.edges:
        for x in G[y]:
            if x==z:
                continue
            for w in G[z]:
                if w==y or x in G[w]:
                    continue
                banned=(set(G[y])|set(G[z]))-{x,w}
                if nx.has_path(G.subgraph(set(G)-banned),x,w):
                    return False
    return True


def certified_support(n,E,G,C):
    for u,v in G.edges:
        universal=G.degree[u]==G.degree[v]==n-1
        if not universal and (C is None or G.degree[u]+G.degree[v]!=n):
            continue
        k,F,_=outside(n,E,{u,v})
        if base(k,F) is not None:
            return True
    # In a complete multipartite graph two nonneighbors have the same
    # open neighborhood. A separate bounded check uses the simple support.
    if all(G.has_edge(u,v) or set(G[u])==set(G[v]) for u,v in combinations(G,2)):
        return True
    if n<=8:
        words=set(matchings(n,list(G.edges))((1<<n)-1))
        todo=[words.pop()] if words else []
        while todo:
            X=todo.pop()
            reached={Y for Y in words if (X^Y).bit_count()==4}
            words-=reached
            todo.extend(reached)
        return not words
    return C is not None and short_bipartite(G)


def switches(E):
    """Half pairs for a parallel replacement or a switch at four vertices."""
    groups=defaultdict(list)
    for i,(a,b,c) in enumerate(E):
        groups[frozenset((a,b))].append((i,))
        for j in range(i):
            u,v,_=E[j]
            S=frozenset((a,b,u,v))
            if len(S)==4:
                groups[S].append((i,j))
    for S,L in groups.items():
        for A,B in combinations(L,2):
            if total(E,A)!=total(E,B):
                yield S,A,B


def atom(n,E,*,cpm=bounded,certified=False):
    """External certification means switch connectivity here, after pinning."""
    assert all(0<=u<n and 0<=v<n and u!=v and 0<=w<4 for u,v,w in E)
    J=base(n,E)
    if J is None:
        return {}
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((u,v) for u,v,c in E)
    C=nx.bipartite.color(G) if nx.is_bipartite(G) else None
    if not certified and not certified_support(n,E,G,C):
        return
    out={total(E,J):J}
    lost=False
    for S,A,B in switches(E):
        pi=drop(total(E,A)^total(E,B))
        if len(out)==4:
            break
        k,T,ids=outside(n,E,S)
        H=[(a,b,pi(c)) for a,b,c in T]
        if C is None:
            W=cpm(k,H)
        else:
            colour=[C[i] for i in range(n) if i not in S]
            W=bipartite_cpm(k,H,colour)
        if W is None or not getattr(W,"complete",True):
            lost=True
            continue
        for p,R in W.items():
            assert total(H,R)==p
            for U in (A,B):
                X=[ids[i] for i in R]+list(U)
                assert sorted(a for i in X for a in E[i][:2])==list(range(n))
                out[total(E,X)]=X
    return out if len(out)==4 or not lost else None
