"""Compare a balanced parity and the full query row under exchangeable bins."""
from fractions import Fraction as F
from itertools import product
from math import comb, exp, log2, prod


def splits(n, limit=None):
    if n == 0:
        yield ()
        return
    for i in range(1, min(n,limit or n)+1):
        for p in splits(n-i,i):
            yield (i,*p)


def compose(sizes):
    coeffs = [1]
    for m in sizes:
        old = coeffs
        coeffs = []
        running = 0
        for j in range(len(old)+m):
            if j < len(old):
                running += old[j]
            if j > m:
                running -= old[j-m-1]
            coeffs.append(running)
    return coeffs


def exchangeable():
    count = 0
    for n in range(2,31,2):
        for sizes in splits(n):
            ways = compose(sizes)
            g = F(prod(m+1 for m in sizes),2**n)
            middle = F(ways[n//2],comb(n,n//2))
            assert g/(n+1) <= middle <= g
            assert ways == ways[::-1]
            assert ways[:n//2+1] == sorted(ways[:n//2+1])
            if n <= 10:
                # Average the squared projection over all balanced supports.
                perms = []
                for word in range(1 << n):
                    if word.bit_count() != n//2:
                        continue
                    orbit = 1
                    for m in sizes:
                        orbit *= comb(m,(word % (1 << m)).bit_count())
                        word >>= m
                    perms.append(F(1,orbit))
                assert sum(perms)/len(perms) == middle
            count += 1
    print('partitions', count)


def recover(n, B):
    # E prod_b (N_b+1) / 2^n by extracting ((1+z)e^z)^B.
    return F(sum(comb(n,i) * prod(B-j for j in range(i)) * B**(n-i)
                 for i in range(min(n,B)+1)),(2*B)**n)


def direct(n, B):
    g = F()
    for placement in product(range(B), repeat=n):
        g += F(prod(placement.count(b)+1 for b in range(B)), 2**n)
    return g/B**n


def comparisons():
    for n in range(2,9):
        for B in (1,2,3):
            assert recover(n,B) == direct(n,B)
    for n in [8,16,32,64,128,256,512]:
        B = 2**round(log2(n*n/log2(n)))
        p = recover(n,B)
        distinct = F(prod(B-i for i in range(n)),B**n)
        assert distinct < p
        print(n,B,'guess',float(p),'distinct',float(distinct),
              'ratio',float(p)*exp(n*n/(8*B)))


if __name__ == '__main__':
    exchangeable()
    comparisons()
