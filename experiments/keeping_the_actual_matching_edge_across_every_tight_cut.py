"""Find a full tight-cut tree and carry the crossing edge, two marks and a lift.

No graph decomposition or starting perfect matching supplied. The callback
receives a local multigraph, after deleting the ends of a prescribed edge,
and must return one matching by index per attainable label, or None.
"""
from collections import defaultdict
from itertools import combinations

from cographic_local_normals import maximum_matching
from retaining_both_marks_on_projected_choice_menus import bounded


def parts(G,V):
    V=set(V)
    while V:
        Q=[V.pop()]
        for a in Q:
            for b in sorted(G[a]&V):
                V.remove(b)
                Q.append(b)
        yield set(Q)


def max_mate(G,V):
    I=sorted(V)
    at={x:i for i,x in enumerate(I)}
    mate=maximum_matching([[at[y] for y in sorted(G[x]&V)] for x in I])
    return {x:I[k] for x,k in zip(I,mate) if k>=0}


def bipartite(G):
    A={min(G):0}
    Q=list(A)
    for u in Q:
        for v in sorted(G[u]):
            if v not in A:
                A[v]=1-A[u]
                Q.append(v)
            elif A[u]==A[v]:
                return
    assert len(A)==len(G)
    X={i for i in G if not A[i]}
    return X,set(G)-X


def hall_cut(G,X,Y):
    # Strict Hall fails in an endpoint deletion precisely at a useful shore.
    for x in sorted(X):
        for y in sorted(Y):
            V=(X|Y)-{x,y}
            m=max_mate(G,V)
            assert len(m)==len(V)
            for a in sorted(X-{x}):
                U={a}
                Q=[a]
                for i in Q:
                    for j in G[i]-{y}:
                        if m[j] not in U:
                            U.add(m[j])
                            Q.append(m[j])
                if len(U)<len(X)-1:
                    N=set.union(*(G[i] for i in U))
                    assert len(N)==len(U)+1
                    return U|N


def barrier(G,x,y):
    # In a matched graph removing x,y gives deficiency at most two.
    V=set(G)-{x,y}
    d=len(V)-len(max_mate(G,V))
    if not d:
        return
    while True:
        odd=[S for S in parts(G,V) if len(S)%2]
        if len(odd)==d:
            # A nontrivial barrier consisting only of singleton components
            # would give a bipartition.
            return max(odd,key=len)
        for v in sorted(V):
            R=V-{v}
            if len(R)-len(max_mate(G,R))==d+1:
                V=R
                d+=1
                break
        else:
            raise AssertionError("Tutte-Berge")


def tight(G):
    # The input is connected, all edges are eligible.
    V=set(G)
    if len(V)<6:
        return
    for x,y in combinations(sorted(V),2):
        C=list(parts(G,V-{x,y}))
        if len(C)>1:
            odd=[U for U in C if len(U)%2]
            if odd:
                return "barrier-pair",max(odd,key=len)
            return "two",C[0]|{x}
    bi=bipartite(G)
    if bi:
        S=hall_cut(G,*bi)
        if S:
            return "Hall",S
        return
    for x,y in combinations(sorted(V),2):
        S=barrier(G,x,y)
        if S:
            return "barrier",S


def neighbors(A):
    G=defaultdict(set)
    for u,v in A.values():
        G[u].add(v)
        G[v].add(u)
    return G


def factors(A,log):
    """A is a connected indexed edge set. Each negative vertex appears twice."""
    todo=[A]
    out=[]
    z=0
    while todo:
        F=todo.pop()
        G=neighbors(F)
        T=tight(G)
        if not T:
            out.append(F)
            continue
        name,S=T
        assert 3<=len(S)<=len(G)-3 and len(S)%2
        z-=1
        if log is not None:
            log.append((name,z,len(S),len(G)))
        for X in (S,set(G)-S):
            todo.append({j:(a if a in X else z,b if b in X else z)
                         for j,(a,b) in F.items() if a in X or b in X})
    return out


def join(L,R):
    out={}
    for x,p in L.items():
        for y,q in R.items():
            assert not p&q
            out[x^y]=p|q
    return out


def route(B,E,root,atom,top,log):
    G=[set(neighbors(F)) for F in B]
    edges=defaultdict(list)
    for i,V in enumerate(G):
        for x in V:
            if x<0:
                edges[x].append(i)
    Q=[root]
    above={root:None}
    for i in Q:
        for x in sorted(G[i]):
            if x>=0 or x==above[i]:
                continue
            j,=[t for t in edges[x] if t!=i]
            assert j not in above
            above[j]=x
            Q.append(j)
    assert len(Q)==len(B)
    messages={}
    for i in reversed(Q):
        F=B[i]
        z=above[i]
        options={}
        for j,ends in F.items():
            u,v,c=E[j]
            T={c:1<<j} if min(u,v) in ends else {0:0}
            for x in ends:
                if x<0 and x!=z:
                    T=join(T,messages[x][j])
            options[j]=T
        pins=[None] if z is None else [j for j,e in F.items() if z in e]
        table={}
        for pin in pins:
            removed=set(F[pin]) if pin is not None else set()
            V=sorted(G[i]-removed)
            pos={x:t for t,x in enumerate(V)}
            R=[]
            codes=[]
            for j,(a,b) in F.items():
                if a in removed or b in removed:
                    continue
                for c,w in options[j].items():
                    R.append((pos[a],pos[b],c))
                    codes.append(w)
            out=(top if pin is None else atom)(len(V),R)
            if out is None or not getattr(out,"complete",True):
                return
            values={}
            for c,L in out.items():
                assert sorted(v for j in L for v in R[j][:2])==list(range(len(V)))
                w=q=0
                for j in L:
                    assert not w&codes[j]
                    w|=codes[j]
                    q^=R[j][2]
                assert q==c
                values[c]=w
            table[pin]=join(options[pin],values) if pin is not None else values
            if log is not None:
                log.append(("call",len(V),len(R),len(table[pin])))
        if z is None:
            return table[None]
        messages[z]=table


def compute(n,E,*,atom=bounded,top=None,log=None):
    """Distance labels use low two bits. Edges are (i,j,label), i!=j."""
    if top is None:
        top=atom
    A={j:(u,v) for j,(u,v,c) in enumerate(E)}
    G=neighbors(A)
    V=set(range(n))
    if set(G)!=V or len(max_mate(G,V))!=n:
        return {}
    eligible={(a,b) for a in G for b in G[a] if a<b
              and len(max_mate(G,V-{a,b}))==n-2}
    A={j:(u,v) for j,(u,v) in A.items() if (min(u,v),max(u,v)) in eligible}
    M={0:0}
    for S in parts(neighbors(A),V):
        B=factors({j:e for j,e in A.items() if e[0] in S},log)
        for i in sorted(range(len(B)),key=lambda t:len(B[t])):
            R=route(B,E,i,atom,top,log)
            if R is not None:
                break
        else:
            return
        M=join(M,R)
    result={}
    for q,w in M.items():
        L=[j for j in range(len(E)) if w>>j&1]
        assert sorted(v for j in L for v in E[j][:2])==list(range(n))
        z=q
        for j in L:
            z^=E[j][2]
        assert not z
        result[q]=L
    return result
