"""Exact small-cube tests and integer probability bounds for sparse permutation checks."""

from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial


def probability_controls(r):
    lines = [sum(1 << (i*r+j) for j in range(r)) for i in range(r)]
    lines += [sum(1 << (i*r+j) for i in range(r)) for j in range(r)]
    masks = [sum(1 << (r*i+j) for i,j in enumerate(p)) for p in permutations(range(r))]
    for word in range(1 << (r*r)):
        s = word.bit_count()
        h = max((word & line).bit_count() for line in lines)
        d = r+s-2*h
        sizes = [(word & m).bit_count() for m in masks]
        misses = sum(x == 0 for x in sizes)
        doubles = sum(x >= 2 for x in sizes)
        assert (misses+doubles)*160*r >= len(masks)*min(d,r)
        pairs = comb(s,2)-sum(comb((word & line).bit_count(),2) for line in lines)
        assert 4*pairs >= s*(s-h)
        assert sum(comb(x,2) for x in sizes) == pairs*factorial(r-2)
        if 2*r == s:
            assert doubles*20 >= len(masks)
    return (1 << (r*r))*len(masks)


def coupon_controls():
    checks = 0
    for r in range(2, 9):
        samples = list(permutations(range(r)))
        nonaligned = sum(p[0]!=0 and p[1]!=1 for p in samples)
        aligned = sum(p[0] not in (0,1) for p in samples)
        marginal = F(r-1,r)
        assert F(nonaligned,len(samples))/marginal**2 == 1+F(1,(r-1)**3)
        assert F(aligned,len(samples)) == 1-F(2,r)
        for m in range(2, 15):
            mean = r*r*marginal**m
            cov_sum = r*r*(r-1)**2*(F(nonaligned,len(samples))**m-marginal**(2*m))
            cov_sum += 2*r*r*(r-1)*(F(aligned,len(samples))**m-marginal**(2*m))
            variance = mean*(1-marginal**m) + cov_sum
            assert 0 <= variance/mean**2 <= 1/mean+(1+F(1,(r-1)**3))**m-1
            checks += 1
    return checks


if __name__ == '__main__':
    print('matrix and permutation tests:', sum(probability_controls(r) for r in (2,3,4)))
    print('two-cell coupon variance enclosures:', coupon_controls())
