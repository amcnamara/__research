"""Exhaustive ordered bipartite incidence arrays, with independent perfect words."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random
from reading_overlapping_squares_of_a_ternary_transport import (
    exact, frames, partitions, strip_order)


def systems(n):
    # Three labelled incidences per left vertex, sorted right neighbour indices.
    remaining = [3]*n
    options = list(combinations_with_replacement(range(n),3))

    def step(rows):
        if len(rows)==n-1:
            last = tuple(i for i,k in enumerate(remaining) for _ in range(k))
            A=rows+[last]
            seen={0}
            while True:
                B={j for i in seen for j in A[i]}
                C={i for i in range(n) if any(j in B for j in A[i])}
                if len(C)==len(seen):
                    if len(C)==n:
                        yield [(u,n+v) for u,row in enumerate(A) for v in row]
                    return
                seen=C
        for row in options:
            for i in row:
                remaining[i]-=1
            if min(remaining)>=0:
                yield from step(rows+[row])
            for i in row:
                remaining[i]+=1
    yield from step([])


def literal(n,E):
    D=defaultdict(list)
    for i,(u,v,p) in enumerate(E):
        D[u,v].append(i)
    # A vertex partition is an unordered set of four-sets. Count local
    # occurrence choices with no fixed closed walk by testing all starts.
    tiles=defaultdict(int)
    for u,v in combinations(range(n),2):
        for a,b in combinations(range(n,2*n),2):
            t=u,v,a,b
            for i,j,k,l in product(D[u,a],D[v,a],D[v,b],D[u,b]):
                def balanced(x):
                    for z in (i,j,k,l):
                        arcs=list(E[z][2])
                        if z in (i,k):
                            x=next(b for a,b in arcs if a==x)
                        else:
                            x=next(a for a,b in arcs if b==x)
                    return x
                tiles[t]+=int(all(balanced(x)!=x for x in range(3)))
    def extend(S,A,m):
        if not S:
            yield tuple(sorted(A)),m
            return
        for t,b in tiles.items():
            if min(S) in t and set(t)<=S:
                yield from extend(S-set(t),A+[t],m*b)
    return dict(extend(set(range(2*n)),[],1))


def words(n,E):
    # Enumerate permutations at left vertices. Test each right vertex separately.
    back=[dict(p.keys()) for _,_,p in E]
    result=[0]*(3*len(E))
    choices=list(permutations(range(3)))
    for X in product(choices,repeat=n):
        groups=[0]*n
        for i,(u,v,p) in enumerate(E):
            groups[v-n]|=1<<back[i][X[u][i%3]]
        if groups==[7]*n:
            for i,(u,v,p) in enumerate(E):
                result[3*i+X[u][i%3]]+=1
    return result


def check(n,rng):
    dist=Counter()
    total=0
    for G in systems(n):
        T=[]
        for e,(u,v) in enumerate(G):
            A=rng.sample(range(3),3)
            T.append((u,v,{(x,y):3*e+x for x,y in enumerate(A)}))
        true=literal(n,T)
        P=list(partitions([0]*n+[1]*n,T))
        dist[len(P)]+=1
        assert len(P)==len(true)<=3
        assert true=={tuple(sorted(C)):frames(T,C)[0] for C in P}
        if P:
            counts=words(n,T)
            for C in P:
                order=strip_order(T,C)
                for i,h in enumerate(counts):
                    value,W,width=exact(T,C,order,i)
                    assert value==h and width<=81
                    if value:
                        assert i in W and len(W)==3*n
                        for j in range(2*n):
                            assert {z[j>=n] for u,v,p in T if j in (u,v)
                                    for z,t in p.items() if t in W}=={0,1,2}
                    else:
                        assert W is False
                    total+=1
    print(n,sorted(dist.items()),total)


if __name__=="__main__":
    rng=Random(195)
    for n in range(1,5):
        check(n,rng)
