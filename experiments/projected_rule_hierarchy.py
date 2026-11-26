"""Monotone alternation of scalar and independent quadratic rule tables."""

from itertools import product
from random import Random
from quadratic_pair_dichotomy import parity


def polynomial_degree(table, n):
    a = [(table >> u) & 1 for u in range(1 << n)]
    for i in range(n):
        for u in range(1 << n):
            if u & (1 << i):
                a[u] ^= a[u ^ (1 << i)]
    return max((x.bit_count() for x,v in enumerate(a) if v),default=0)


def scalar_chain(n,d):
    tables = [f for f in range(1 << (1 << n)) if polynomial_degree(f,n) <= d]
    robust = {f:polynomial_degree(f,n) >= 2 for f in tables}
    height = {}
    for f in sorted(tables,key=int.bit_count):
        height[f]=max((height[g]+int(robust[g]!=robust[f])
                       for g in height if g & f == g),default=0)
    assert max(height.values()) == 4
    return len(height)


def product_chain(h):
    chain=[[0]*h,[1]*h]
    for j in range(h):
        s=chain[-1][:]
        s[j]=3
        chain.append(s)
        s=s[:]
        s[j]=7
        chain.append(s)
    s=chain[-1][:]
    s[0]=15
    chain.append(s)
    sign=[all(polynomial_degree(f,2)==2 for f in s) for s in chain]
    assert all(a!=b for a,b in zip(sign,sign[1:])) and not sign[0]
    assert all(all((a&b)==a for a,b in zip(u,v)) for u,v in zip(chain,chain[1:]))
    return len(chain)-1


def main():
    count=sum(scalar_chain(n,d) for n,d in ((2,2),(3,2),(3,3)))
    rng=Random(2263)
    checks=0
    for n,d in ((7,2),(8,3)):
        terms=[m for m in range(1 << n) if m.bit_count()<=d]
        all_x=list(range(1 << n))
        light=[x for x in all_x if x.bit_count()<=2*d]
        def value(polynomial,x):
            return parity(sum(1 << j for j,m in enumerate(polynomial) if (x&m)==m))
        for _ in range(40):
            f=rng.sample(terms,min(12,len(terms)))
            g=f if rng.randrange(3)==0 else rng.sample(terms,min(9,len(terms)))
            assert all(not value(g,x) or value(f,x) for x in all_x) == all(
                not value(g,x) or value(f,x) for x in light)
            checks+=1
    print(count,'ordered scalar tables in the alternation checks;',checks,'light-support inclusion tests;')
    print('attained alternations by quadratic output size:', [product_chain(h) for h in range(1,9)])


if __name__=='__main__':
    main()
