"""Effective estimator and direct checks of affine-sign-estimator.md and its minor rules."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random
from paired_grassmann_weights import rank, orthogonal_basis, histogram, direct, p, subspaces


@lru_cache(None)
def hist(n):
    return histogram(n)


def exact(n, words):
    if n == 0:
        return F(bool(words))
    if not words:
        return F(0)
    if len(words)==1:
        return p(n)
    if len(words)==2:
        u,v=words
        return 2*p(n)*(1-p((u^v).bit_count()))
    return direct(hist(n), n, sum(1<<u for u in words))


def span(basis):
    values=[0]
    for v in basis:
        values += [v^x for x in values]
    return values


def systematic(n, equations):
    # Translate by any affine solution. Only consistency and the direction space matter.
    aug=[a|(b<<n) for a,b in equations]
    if rank(aug)>rank([a for a,b in equations]):
        return None
    basis=orthogonal_basis([a for a,b in equations],n)
    # The returned kernel basis has private unit coordinates at the free positions.
    cols=[sum(((v>>i)&1)<<h for h,v in enumerate(basis)) for i in range(n)]
    retained=list(cols)
    for h in range(len(basis)):
        retained.remove(1<<h)
    return len(basis),retained


def affine_estimate(n, equations, eps):
    """Uniform theorem algorithm. The exact terminal enumeration has a very large bound."""
    eps=F(eps)
    if eps<=0:
        raise ValueError("positive tolerance required")
    data=systematic(n,equations)
    if data is None:return F(0)
    k,cols=data
    if not n:return F(1)
    if eps>=F(1,4):return F(1,4)
    j=t=2
    while (1-F(1,2**j))*(1-(1-2*F(9,32))**t)<1-2*eps:
        j+=1
        t+=1
    q=2*j*t+3
    if rank(cols).bit_length()-1>=2*comb(2*q-2,q-1):
        return F(1,2)
    rows=[sum(((c>>i)&1)<<l for l,c in enumerate(cols)) for i in range(k)]
    groups=len(set(rows))+len(set(cols))
    cap=1
    while F(32*groups,2**cap)>eps:
        cap+=1
    def first_copies(seq):
        counts={}
        for i,a in enumerate(seq):
            counts[a]=counts.get(a,0)+1
            if counts[a]<=cap:yield i
    kept_rows=list(first_copies(rows))
    kept_cols=list(first_copies(cols))
    knew=len(kept_rows)
    basis=[(1<<i)|sum(((cols[l]>>r)&1)<<(knew+b) for b,l in enumerate(kept_cols))
           for i,r in enumerate(kept_rows)]
    nnew=knew+len(kept_cols)
    return p(n)/p(nnew)*exact(nnew,span(basis))


def sign(rows,truth):
    m=len(rows)
    answer=0
    for w in range(1<<m):
        if truth>>w&1:
            cols=[sum(((r>>(2*i+((w>>i)&1)))&1)<<a for a,r in enumerate(rows)) for i in range(m)]
            answer^=int(rank(cols)==m)
    return answer


def series_wordlist(m,j,T0,T1):
    return [s|(w<<j) for s in range(1<<j) for w in range(1<<m)
            if (T1 if s.bit_count()%2 else T0)>>w&1]


def test_series():
    cases=0
    rng=Random(812)
    for m,j in ((0,1),(0,2),(0,3),(1,1),(1,2),(2,1)):
        tables=(list(product(range(1<<(1<<m)),repeat=2)) if m<=1 else
                [(rng.randrange(16),rng.randrange(16)) for _ in range(12)])
        pool=range(1<<(2*m))
        for T0,T1 in tables:
            U=V=lim=0
            for R in product(pool, repeat=m):
                quiet=0
                for z in pool:
                    Z=R+(z,)
                    quiet+=not any(sign(tuple(Z[i] for i in I),T0^T1)
                                   for I in combinations(range(m+1),m))
                rho=F(quiet,len(pool))
                base=sign(R,T0)
                U+=base*rho**j+(1-rho**j)/2
                V+=(1-rho)/2
                lim+=base if rho==1 else F(1,2)
            total=len(pool)**m
            U,V,lim=U/total,V/total,F(lim,total)
            assert abs(U-lim)<=F(1,2**(j+1))
            c=F(2,2**(m+1)-1)
            predicted=(U+c*(1-F(1,2**j))*V)/p(m)
            analytic=exact(m+j,series_wordlist(m,j,T0,T1))/p(m+j)
            assert predicted==analytic,(m,j,T0,T1,predicted,analytic)
            cases+=1
    return cases


def test_sampler():
    checks=0
    rng=Random(270)
    for m,s,j in ((1,2,1),(1,3,2),(2,2,1)):
        N=m+j
        pool=range(1<<s)
        Bs=[B for B in product(range(1<<N),repeat=m) if rank(B)==m]
        for _ in range(4):
            values={}
            def fun(rows):
                key=frozenset(span(rows))
                if key not in values:values[key]=rng.randrange(2)
                return values[key]
            mean=F(sum(fun(rows) for rows in product(pool,repeat=m)),len(pool)**m)
            variance=0
            for H in product(pool,repeat=N):
                vals=span(H)
                G=F(sum(fun(tuple(vals[i] for i in B)) for B in Bs),len(Bs))
                variance+=(G-mean)**2
            variance/=len(pool)**N
            assert variance<=mean*(1-mean)/2**j
            checks+=1
    return checks


def test_minors_and_estimator():
    checks=0
    for n in range(1,4):
        for k in range(n+1):
            for G in subspaces(n,k):
                words=span(G)
                d=exact(n,words)/p(n)
                eq=[(a,0) for a in orthogonal_basis(G,n)]
                assert affine_estimate(n,eq,F(1,10))==d*p(n)
                for bit in range(n):
                    punct=lambda w:(w%(1<<bit))|((w>>(bit+1))<<bit)
                    for subset in (words,[w for w in words if not w>>bit&1]):
                        assert exact(n-1,list(set(map(punct,subset))))/p(n-1)<=d
                        checks+=1
    assert affine_estimate(0,[],F(1,10))==1
    assert affine_estimate(2,[(3,0),(3,1)],F(1,10))==0
    # One long parallel group genuinely hits the cap (exact handles its two words).
    n=40
    equations=[(1|(1<<i),0) for i in range(1,n)]
    assert abs(affine_estimate(n,equations,F(1,10))-2*p(n)*(1-p(n)))<=F(1,10)
    return checks


def test_stars():
    checks=0
    for j in range(2,10):
        for w in range(1<<j):
            cols=[1<<((i+((w>>i)&1))%j) for i in range(j)]
            assert (rank(cols)==j)==(w in (0,(1<<j)-1))
            checks+=1
    return checks


if __name__=="__main__":
    print("Series corank-strata probabilities, including zero-arity cases:",test_series())
    print("Exact averaging-operator variance comparisons:",test_sampler())
    print("Affine code minor and end-to-end estimates:",test_minors_and_estimator())
    print("Bell-star determinant gates:",test_stars())
