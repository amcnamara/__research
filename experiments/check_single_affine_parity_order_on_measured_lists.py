"""Check the original names and the projected one-row order algorithm."""
from collections import Counter
from itertools import combinations,product
from random import Random

from check_bisections_of_path_products_on_mixed_equations import (
    columns, pair, closure, emit, value, observe, price,
    projection, rank, pair_lift,
)
from exact_parity_parts_by_repeated_row_lifts import factors,union,raw
from obtaining_exact_parity_parts_at_one_lost_dimension import recover as earlier
from checking_recovered_parts_by_enumerating_their_total_loss import costs,truth
from one_affine_direction_in_the_physical_order_test import (
    representation, recognize, candidates, incidence, forest, quotient, public,
)
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_horn_deletions_that_change_under_identical_mixed_rows import masks



def triangles(m):
    x=4
    n=3
    G=[]
    for j in range(m):
        a,b,c=[1<<(n+j) for j in range(3)]
        n+=3
        G.extend([(x,1,a,b,1),(x,1,b,c,0),(x,1,c,a,0)])
    return n,G,[y for g in G for y in pair(*g)]

def projected(m):
    x,p,q,u,i,j=[1<<a for a in range(2,8)]
    T=[(p,i,u,q),(p,u,j,q)]+[(p,1<<a,q) for a in range(8,8+m-2)]
    G=[(x,1,a,b,int(k==1 and u in (a,b)))
       for k,P in enumerate(T) for a,b in zip(P,P[1:])]
    return m+6,G,[c for g in G for c in pair(*g)]


def bridge(a,r,s,t):
    # One odd direct edge and a odd triangles. Labels 2..a+1 are ports.
    edges=[(0,1,1)]
    fresh=a+2
    for i in range(a):
        b=i+2
        edges.extend([(b,fresh,1),(fresh,fresh+1,0),(b,fresh+1,0)])
        fresh+=2
    for j,k in enumerate((r,s,t)):
        path=[0]+(list(range(2,a+2)) if j==0 else [])+list(range(fresh,fresh+k))+[1]
        fresh+=k
        edges.extend((u,v,0) for u,v in zip(path,path[1:]))
    G=[(4,1,8<<i,8<<j,e) for i,j,e in edges]
    return 3+fresh,G,[p for g in G for p in pair(*g)]


def complete(parity):
    G=[(4,1,8<<i,8<<j,parity*int(k==0))
       for k,(i,j) in enumerate(combinations(range(4),2))]
    return 7,G,[p for g in G for p in pair(*g)]


def check_width(A,L,d):
    P=recognize(A,L,d)
    if P is not None:
        w,l=price(A,L,P)
        assert w<=d and l<=1
    return P is not None


def tiny():
    results=Counter()
    for mask in product(range(3),repeat=6):
        G=[(1,1,2<<i,2<<j,v-1)
           for (i,j),v in zip(combinations(range(4),2),mask) if v]
        L=[{i|a,i|b} for i,_,a,b,_ in G]
        V=[truth(5,g) for g in G]
        for d in (2,3,4):
            p=check_width(V,L,d)
            assert p==(min(costs(G,V,d))<=1)
            assert p==(earlier(V,L,d) is not None)
            results[rank(V)-rank(projection(L)),p]+=1
    print('truth table checks',sum(results.values()),dict(results))
    L=[set(e) for e in combinations(range(5),2)]
    M=projection(L)
    counts=Counter()
    for word in range(1<<len(L)):
        V=[2*v+((word>>j)&1) for j,v in enumerate(M)]
        for d in (3,4):
            found=check_width(V,L,d)
            assert found==(earlier(V,L,d) is not None)
            counts[d,found]+=1
    print('five-name full',sum(counts.values()),dict(counts))
    rng=Random(167)
    sparse=Counter()
    for _ in range(1024):
        n=rng.randrange(5,8)
        edges=list(combinations(range(n),2))
        L=[set(e) for e in rng.sample(edges,rng.randrange(n-1,n+4))]
        V=[2*v+rng.randrange(2) for v in projection(L)]
        for d in (n//2+1,n-1):
            ok=check_width(V,L,d)
            assert ok==(earlier(V,L,d) is not None)
            sparse[ok]+=1
    print('sparse',sum(sparse.values()),dict(sparse))


def fixed(a):
    n,G,H=bridge(a,1,1,2*a)
    V,L=columns(n,H)
    W,ix,e=representation(V,L)
    assert e==1 and len(factors(W))==1
    d=3*a+3
    assert not pair_lift(W,L,d)
    # The first projected line merges names 0 and 1 in this order.
    C=list(candidates(W,ix))
    z,E=C[1]
    assert E=={12,20}
    P=factors([w^z if w&(z&-z) else w for w in W])
    assert len(P)==4
    labels=[union(L,g)-E for g in P]
    adj=incidence(labels,{})
    assert forest(adj) is None
    assert sum(map(len,adj.values()))//2-len(adj)+3==a-1
    stats={}
    assert recognize(V,L,d-1) is None
    got=recognize(V,L,d,stats)
    assert stats=={'route':'projected','lines':2,'fixed':1}
    assert price(V,L,got)==(d,1)
    assert quotient(W,L,1,set(),d,stats) is None
    assert not check_width(projection(L),L,a+3)
    assert check_width(projection(L),L,a+4)
    print('shared names',a,n,len(G),'cycle rank',a-1,'order',d)


def measured(case,d,plain):
    n,G,H=case
    assert closure(n,H)[0]==set(H)
    N,rows,_,_=emit(n,H,2,1818)
    obs=observe(N,rows)
    A=sorted(closure(n,obs.H)[0])
    V,L=columns(n,A)
    stats={}
    P=recognize(V,L,d,stats)
    assert P is not None and price(V,L,P)[0]==d and not check_width(V,L,d-1)
    M=projection(L)
    assert check_width(M,L,plain) and not check_width(M,L,plain-1)
    out=obs.lift(0)
    assert not any(value(N,out,r) for r in rows)
    print('print',N,len(rows),rank(V),rank(M),d,plain,stats)


def twists():
    rng=Random(1818)
    for case,d in ((triangles(4),6),(projected(4),5),(bridge(2,1,1,4),9)):
        n,G,H=case
        V,L=columns(n,H)
        for trial in range(40):
            b=rng.getrandbits(n)
            order=rng.sample(range(n),n)
            def perm(w):
                return sum(1<<order[i] for i in raw.bits(w))
            F=[(perm(s),perm(s&(v^b))) for s,v in H]
            rng.shuffle(F)
            U,K=columns(n,F)
            assert check_width(U,K,d) and not check_width(U,K,d-1)
            assert all((s&perm(b))!=v for s,v in F)
    print('translated and reordered trials',120)


def dense():
    n=4
    H=[w for g in [(1,1,2,4,0),(2,1,1,8,0),(4,1,1,8,0),(8,1,2,4,1)] for w in pair(*g)]
    N,rows,_=hidden(n,masks(n,H),1818)
    r,A=public(N,rows,2)
    V,L=columns(n,raw.corner_list(r))
    assert rank(V)==rank(projection(L))+1
    assert price(V,L,A)==(2,0)
    print("dense",N,len(rows),len(A))


if __name__=="__main__":
    tiny()
    dense()
    twists()
    for a in (2,3,5,9,15):
        fixed(a)
    measured(triangles(4),6,3)
    measured(projected(4),5,4)
    measured(complete(0),4,4)
    measured(complete(1),3,4)
    measured(bridge(2,1,1,4),9,6)
    measured(bridge(9,1,1,18),30,13)
