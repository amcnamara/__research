"""An initial address order with no short leading term on a long prefix."""
from itertools import combinations
from math import comb
from random import Random

from prolonging_quadratic_tests_on_the_public_address import (
    apply, ones, insert, matrix, minors, prolong, rank_one_size,
)


def colours(k,D):
    """Coordinates of vec(B). First are colour sums over D submatrices."""
    assert 2<=D<=k and k>=4
    m = k//D
    first = [sum(1<<((a*m+i)*k+a*m+j) for a in range(D))
             for i in range(m) for j in range(m)]
    ignore = {next(ones(z)) for z in first}
    rows = first+[first[0]^(1<<j) for j in range(k*k) if j not in ignore]
    # Use a second sum as an extra pivot in the two-colour
    # case if adding the unit would leave one singleton.
    if min(z.bit_count() for z in rows)==1:
        assert D==2 and len(first)>=2
        rows = [z if z.bit_count()!=1 else z^first[1] for z in rows]
    assert len(rows)==k*k and all(z.bit_count()>=2 for z in rows)
    return rows,len(first)


def change(rows,shift,words):
    return sorted(shift^sum(((u&x).bit_count()%2)<<i for i,u in enumerate(rows))
                  for x in words)


def inverse(rows,shift):
    T = {}
    for i,row in enumerate(rows):
        x,y = row,(2<<i)^(shift>>i&1)
        while x:
            j = x.bit_length()-1
            if j not in T:
                T[j] = x,y
                break
            a,b = T[j]
            x ^= a
            y ^= b
        assert x
    out = [1]
    for i in range(len(rows)):
        x,y = T[i]
        out.append(y^apply(out[1:],x^(1<<i)))
    return out


def transported(k,M):
    return [tuple((u,v) for i,j in pair for u in ones(M[i]) for v in ones(M[j]))
            for pair in minors(k)]


def border(k,D,seed=587):
    rows,r = colours(k,D)
    n = k*k
    mask = Random(seed).getrandbits(n)
    words = change(rows,mask,sorted({matrix(k,x,y)
                                     for x in range(1<<k) for y in range(1<<k)}))
    # Take all functions on this entire range, even ones outside a proof
    # system. A leading term is exactly a dependence on earlier columns.
    pivots = {}
    survivors = []
    for t in range(D+1):
        for z in sorted(sum(1<<i for i in a) for a in combinations(range(n),t)):
            values = sum(1<<j for j,w in enumerate(words) if z&w==z)
            before = len(pivots)
            insert(pivots,values)
            if z<(1<<r):
                assert len(pivots)>before
                survivors.append(z)
    assert len(survivors)==sum(comb(r,t) for t in range(D+1))
    print('ordered',n,r,D,len(survivors),len(words),flush=True)
    if k<=5:
        T = inverse(rows,mask)
        sizes,found = prolong(n,transported(k,T),8**k)
        assert sizes==[rank_one_size(k,t) for t in range(k+2)]
        assert found==words
        print('transport',sizes,len(found),flush=True)


if __name__=='__main__':
    border(4,2)
    border(5,2,873)
    border(6,3)
