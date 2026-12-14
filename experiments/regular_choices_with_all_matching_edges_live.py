"""Densify a connected matching-covered graph, preserving every attainable mark.

A tuple in the edge list is (first vertex,second vertex,two-bit mark).
Only the first endpoint carries that mark. The expanded demand on edge
coordinates is zero. None of the expanded edges is removed as ineligible.
"""
from functools import reduce
from operator import xor

from cographic_local_normals import perfect_matching
from dense_marked_choices_on_long_alternating_routes import menus


def matching(n,E,j=None):
    """One ordinary matching, optionally through a specified edge."""
    adj=[[] for _ in range(n)]
    blocked=set(E[j][:2]) if j is not None else set()
    edges={}
    for k,(u,v,_) in enumerate(E):
        if (u in blocked or v in blocked) and k!=j:
            continue
        if (u,v) not in edges:
            edges[u,v]=edges[v,u]=k
            adj[u].append(v)
            adj[v].append(u)
    mate=perfect_matching(adj)
    if mate is not None:
        return [edges[i,v] for i,v in enumerate(mate) if i<v]


def weights(n,E,copies=5):
    """Cover every edge by matchings. Reuse each cover when possible."""
    w=[0]*len(E)
    for j in range(len(E)):
        if not w[j]:
            J=matching(n,E,j)
            if J is None:
                raise ValueError("prune ineligible edges first")
            for k in J:
                w[k]+=copies
    return w


def blow(n,E,w):
    """Return vertex count, edge list and original edge indices (-1 inside)."""
    s=sum(w[i] for i,(u,v,_) in enumerate(E) if 0 in (u,v))
    N=2*s+3
    assert s>=5 and len(w)==len(E)
    F=[(v*N+i,v*N+s+2+j,0) for v in range(n) for i in range(s+2)
       for j in range(s+1) if i not in (j,j+1)]
    used=[1]*n
    labels=[-1]*len(F)
    for k,(c,(a,b,x)) in enumerate(zip(w,E)):
        assert c>0 and a!=b
        F.extend((a*N+used[a]+i,b*N+used[b]+i,x) for i in range(c))
        used[a]+=c
        used[b]+=c
        labels.extend([k]*c)
    assert used==[s+1]*n
    return n*N,F,labels


def check(n,E,J):
    assert sorted(i for j in J for i in E[j][:2])==list(range(n))
    return reduce(xor,(E[j][2] for j in J),0)


def pull(n,E,F,labels,Y):
    J=[labels[j] for j in Y if labels[j]!=-1]
    assert check(n,E,J)==reduce(xor,(F[j][2] for j in Y),0)
    return J


def lift(n,E,J,N,F,labels,avoid=()):
    """Avoid a set of external copies, while retaining an arbitrary base word."""
    state=set(avoid)
    alive=set(J)
    outside=[]
    for j,(a,b,c) in enumerate(F):
        k=labels[j]
        if k in alive and a not in state and b not in state:
            outside.append(j)
            alive.remove(k)
    assert not alive
    blocked={a for j in outside for a in F[j][:2]}
    left=sorted(set(range(N))-blocked)
    ind={v:i for i,v in enumerate(left)}
    I=[j for j,(a,b,_) in enumerate(F)
       if labels[j]==-1 and a in ind and b in ind]
    H=[(ind[F[j][0]],ind[F[j][1]],0) for j in I]
    inner=matching(len(left),H)
    assert inner is not None
    Y=outside+[I[i] for i in inner]
    assert check(N,F,Y)==check(n,E,J)
    assert sorted(pull(n,E,F,labels,Y))==sorted(J)
    return Y


def choose(N,F,Y):
    T=[None]*N
    for j in Y:
        a,b,c=F[j]
        T[a]=(4<<j)^c
        T[b]=4<<j
    assert reduce(xor,T,0)==check(N,F,Y)
    return T


def literal(n,E,limit=14):
    """Tiny direct control, independent of the dense detector."""
    assert n<=limit
    def visit(S):
        if not S:
            yield []
            return
        z=min(S)
        for j,(a,b,c) in enumerate(E):
            if z in (a,b) and a in S and b in S:
                for J in visit(S-{a,b}):
                    yield J+[j]
    return {check(n,E,J):J for J in visit(set(range(n)))}


def trial(n,E,copies,all_edges=False):
    w=weights(n,E,copies)
    N,F,labels=blow(n,E,w)
    if all_edges:
        for j in range(len(F)):
            J=matching(N,F,j)
            assert J and j in J
            pull(n,E,F,labels,J)
    R=literal(n,E)
    for J in R.values():
        Y=lift(n,E,J,N,F,labels)
        X=choose(N,F,Y)
        assert all(x in T for x,T in zip(X,menus(N,F)))
    print("retained",n,len(E),copies,N,len(F),int(all_edges),sorted(R),flush=True)


if __name__=="__main__":
    from forcing_matching_marks_with_an_odd_ring_after_removing_periods import four
    from itertools import combinations
    trial(*four(),3,True)
    trial(*four(),5,True)
    trial(2,[(0,1,c) for c in (0,1,2,3)],5,True)
    trial(6,[(i,j,(i+j*j)%4) for i,j in combinations(range(6),2)],3)
    trial(6,[(i,j,(i*j)%4) for i in range(3) for j in range(3,6)],5,True)
