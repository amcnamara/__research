"""Sixty-site translations, local affinities and the literal optimized-star Laplace bound."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_weak_filter_on_the_original_marked_sat_lift import (
    DEGREE, directed_label_estimates, syndrome,
)


def root_statistics(columns, syndrome_word, roots, *, rounds):
    sites,sent = directed_label_estimates(columns,syndrome_word,burn=rounds,majority=1)
    residuals = []
    for i,region in roots:
        value = syndrome_word & region
        for j,(row,estimates) in enumerate(zip(sites,sent)):
            if j != i:
                for site,bit in zip(row,estimates):
                    if region & site and bit:
                        value ^= site
        residuals.append(value)
    return residuals


def shifted_sixty_site_trees():
    # Each of the 120 sockets has a four-site nuisance mark with three private checks.
    roots = [(i, ((1 << 60)-1) << (60*i)) for i in range(2)]
    columns = [sum(1 << (60*i+j) for j in (0,1,30,31)) for i in range(2)]
    columns += [(1<<j) | (7 << (120+3*j)) for j in range(120)]
    rng = Random(54321)
    checks = 0
    for _ in range(100):
        e = rng.getrandbits(len(columns))
        packed = syndrome(columns,e)
        expected = [a if e & (1<<i) else 0 for i,a in enumerate(columns[:2])]
        assert root_statistics(columns,packed,roots,rounds=1)==expected
        for shift in [columns[0],columns[1],columns[0]^columns[1],rng.getrandbits(120)]:
            shifted = root_statistics(columns,packed^shift,roots,rounds=1)
            assert shifted==[v^(shift&region) for v,(_,region) in zip(expected,roots)]
            checks += 2
    return checks


def literal_coefficient():
    # Two marked pairs contribute four literal truths, independently of the other 28 pairs.
    p = [F(comb(14,j)*3**(14-j),4**14) for j in range(15)]
    mean = coefficient = F(0)
    samples = 0
    for a,b,c,d in product((0,1),repeat=4):
        for i,u in enumerate(p):
            for j,v in enumerate(p):
                cost = min(i+int(not(a or b)),j+int(not(c or d)))
                mean += u*v*cost/16
                coefficient += (-1)**(a+b+c+d)*u*v*cost/16
                samples += 1
    assert mean==F(405989817103029675,144115188075855872)
    assert coefficient==F(1564232384641751,144115188075855872)
    prob = F(1,98304**2+1)
    assert DEGREE**3*prob**2+3*DEGREE*prob < F(1,2)
    assert 3*DEGREE**2*prob/2**16 < F(1,2)
    # A union bound on the root's 60D noncentral incoming messages.
    assert F(60*DEGREE,3*DEGREE**2*2**256) < F(1,2**256)
    lam = F(1,2**18)
    # 2 sqrt(2 delta) <= 3/2^128 and 2 sqrt(p) <= 2/98304.
    penalty = F(225,2)*lam + F(30,98304) + F(45*2**60,2**128)
    gap = mean-penalty-F(45,16)-F(60,30000)
    assert gap>F(1,1000)
    return samples, float(mean), float(coefficient), float(gap)


def fourier_laplace_controls():
    # Two independent residual pairs, each supported on 00 and 11. A common
    # arbitrary signed phase can entangle both groups, including through its garbage.
    weights = (5,2,3,1)
    localloss = ((0,2,1,3),(1,0,3,1))
    checks = 0
    for d0,d1 in ((3,7),(7,4),(2,5)):
        amp = [((d0 if not (i&1) else 1)*(d1 if not (i&2) else 1)) for i in range(4)]
        mass = sum(a*a for a in amp)
        masks = (0,3,12,15)
        for z in (F(1,2),F(3,4),F(31,32)):
            bound = F(1)
            for costs,den in zip(localloss,(d0,d1)):
                f = [z**c for c in costs]
                avg = sum(f)/4
                coeff = sum(v*(-1)**x.bit_count() for x,v in enumerate(f))/4
                bound *= avg + abs(coeff)*F(2*den,den*den+1)
            for signs in range(16):
                vec = [v*(-1 if signs & (1<<i) else 1) for i,v in enumerate(amp)]
                for flagged in (False,True):
                    acc = F(0)
                    for x in range(16):
                        v = [a*(-1)**((x & m).bit_count()%2) for a,m in zip(vec,masks)]
                        if flagged:
                            y0 = sum(F(q*weights[i],5) for i,q in enumerate(v))
                            y1 = sum(F(q,5) for i,q in enumerate(v) if i)
                        else:
                            y0,y1 = sum(v),0
                        acc += z**(localloss[0][x&3]+localloss[1][x>>2])*(y0*y0+y1*y1)
                    assert acc/(16*mass) <= bound
                    checks += 1
    return checks


if __name__=="__main__":
    print("Translated 60-site residuals", shifted_sixty_site_trees())
    print("Literal bank terms, fair loss, marked coefficient and net per-star margin",
          literal_coefficient())
    print("Joint Laplace bounds with signed phases and controlled garbage",fourier_laplace_controls())
