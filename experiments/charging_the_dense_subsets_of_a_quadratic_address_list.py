"""Tests of weighted localization for quadratic signs.

These are controls on its precise kernel hypotheses. They make no claim
that an abstract kernel is the signed table of a SAT formula.
"""
from fractions import Fraction as Q

import numpy as np


def line():
    # Polar of sum_{j<i} x_{2j} x_{2j+1}. The distance is 2 |i-i'|.
    h, n = 1024, 8193
    weight = np.ones(n, dtype=np.int64)
    weight[0::2048] = 10**8
    weight[1024::2048] = 10**4
    prefix = np.r_[0, np.cumsum(weight)]
    at = np.arange(n)

    def bounds(r):
        return np.maximum(0, at-r//2), np.minimum(n-1, at+r//2)

    def mass(r):
        lo, hi = bounds(r)
        return prefix[hi+1]-prefix[lo]

    # Every heavy ball has radius less than h/128.
    reference = mass(h)
    crossing = np.zeros(n, dtype=int)
    count = 0
    for r in range(1, h//128+1):
        heavy = h*mass(r) > 128*r*reference
        lo, hi = bounds(r)
        np.add.at(crossing, lo[heavy], 1)
        np.add.at(crossing, hi[heavy], -1)
        count += int(heavy.sum())
    down = crossing.cumsum()[:-1] > 0
    quotient = np.r_[0, np.cumsum(np.where(down, 0, 2))]
    assert down.sum() > 0
    assert np.convolve(down.astype(int), np.ones(h//16, dtype=int), 'valid').max() < h//32
    assert (np.diff(quotient) == 0).sum() == down.sum()
    for i in range(n):
        j = np.searchsorted(quotient, quotient[i]+2*h)
        assert 2*(j-1-i) <= 8*h
    # The denominator for the normalized bump is at least half the
    # square root of the corresponding unnormalized local mass.
    def bump(i):
        v = np.sqrt(weight)*np.maximum(0, 1-np.abs(quotient-quotient[i])/(2*h))
        norm2 = v @ v
        assert 4*norm2 >= reference[i] - 1.e-6
        return v/np.sqrt(norm2)

    checks = 0
    for i in [0, 3, 5, 15, 172, 1019, 1024, 1097, 2047, n-6, n-1]:
        a = bump(i)
        for r in (2, 4, 6, 8, 10, 32, 100, 512, 1024):
            nbr = [j for j in (i-r//2, i+r//2) if 0 <= j < n]
            score = 0
            for j in nbr:
                b = bump(j)
                if quotient[i] == quotient[j]:
                    assert np.array_equal(a, b)
                else:
                    assert h*mass(r)[i] <= 128*r*reference[i]
                score += weight[j]*np.sum((a-b)**2)
                checks += 1
            assert score/int(weight.sum()) <= 512*Q(r,h)**3 + 1.e-14, (i,r,score, reference[i], [(j, weight[j]) for j in nbr])
    print("line, balls, zero edges, measured pairs", n, count, down.sum(), checks)


def rank(a):
    pivots = {}
    for row in a:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def polar(r, i, u):
    # Successive toggles round the cycle. Extra independent star u.
    m = 2*r+2
    bits = (r**3-1).bit_length()
    a = [0]*(2*m+1+bits)
    for k in range(i):
        j = 2*(k % m)
        a[j] ^= 1 << (j+1)
        a[j+1] ^= 1 << j
    a[2*m] = u << (2*m+1)
    for k in range(bits):
        a[2*m+1+k] = ((u >> k) & 1) << (2*m)
    return a


def cycle(r):
    m, d = 4*r+4, r**3
    c = Q(1, 2*(r+1)**2)
    lam = 1+c
    if r < 30:
        for i in range(m):
            p = polar(r, i, 0)
            for j in range(m):
                for u in (0, d-1):
                    q = polar(r, j, u)
                    distance = rank([a ^ b for a,b in zip(p,q)])
                    assert distance == 2*min(abs(i-j), m-abs(i-j))+2*bool(u)
    # Leading minors of paths of length through 2r+1 vertices.
    a, b = Q(1), Q(1)
    for _ in range(2*r):
        a, b = b, b - (lam/2)**2*a
        assert b > 0
    # Full matrix is (I + cycle kernel tensor J_d)/2.
    val = (1-lam+Q(1,d))/(2*m)
    assert c*d > 1 and c*(2*(r+1)**2) == 1
    assert -Q(1,16) < val*r**3 < -Q(1,128)
    print("cycle, radius, sparse allowance, scaled negative",
          m*d, 2*r, 2*(r+1)**2, float(val*r**3))


if __name__ == "__main__":
    line()
    for order in (8, 16, 32, 64, 128, 256):
        cycle(order)
