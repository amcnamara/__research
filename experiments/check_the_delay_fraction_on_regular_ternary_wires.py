"""Exact register-count audit for the fixed rational delay corollary."""

from fractions import Fraction as Q
from math import ceil


def counts(rho, b, core):
    # b is one eighth of the original length. core counts D, including
    # every twin wire, zero tap and group. No representability promise here.
    if not 0 < rho < Q(9,64) or min(b,core)<1:
        raise ValueError("require a strict surplus")
    u = max(1,8*rho)
    c = 64
    while True:
        weight = Q(9,4)*Q(c-1,c)**3
        if weight > 2*u:
            break
        c *= 2
    a,d = rho.as_integer_ratio()
    k = max(2,1+(2*u*core+2*a)//((weight-2*u)*b))
    j = ceil(Q(u*(k*b+core),a))
    length, t = j*d, j*a
    assert length*rho == t
    assert length >= 8*k*b+8*core
    assert k*b+core <= t and 2*t < weight*k*b
    return c,k,length,t,weight*k*b-2*t


if __name__ == "__main__":
    ratios = {Q(p,q) for q in range(2,257) for p in range(1,q) if 64*p<9*q}
    totals = 0
    for rho in ratios:
        for b,D in ((1,1),(64,8336),(1<<64,10**50)):
            counts(rho,b,D)
            totals += 1
    print("Rational delay and dimension pairs",totals)
    for rho in (Q(1,8),Q(2,15),Q(7,50),Q(9,64)-Q(1,2**20)):
        print("Rate, field multiplier, k, N, t, strict excess",rho,*counts(rho,64,8336))
    assert 2*max(1,8*Q(9,64)) == Q(9,4)
