"""Exact translated-pair identities and all six optimal-completion certificates on a literal print."""

from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from random import Random

from cyclotomic_one_color_vote_sources import (
    cyclic_convolution, integral_norm_ceiling, kernels, signed_rows, slope_classes,
    spectral_power_bound,
)
from signed_literal_votes_on_matching_error_sources import balanced_layer_corner


def convolution_checks():
    rng = Random(152)
    checks = 0
    for q in range(1,26):
        for bits in (2,11,94):
            x,y = ([rng.randrange(-(1<<bits),1<<bits) for _ in range(q)] for _ in range(2))
            assert cyclic_convolution(x,y) == [sum(x[i]*y[(j-i)%q] for i in range(q)) for j in range(q)]
            checks += q
    return checks


def grouped_covariances():
    q = 193
    classes = slope_classes(q)
    rng = Random(2401)
    trials = []
    for j,c,k in kernels(q,classes):
        sites = [[[rng.randrange(2) for _ in range(q)] for _ in (0,1)] for _ in range(3)]
        sites[j] = [[u^c]*q for u in (0,1)]
        i,h = [i for i in range(3) if i!=j]
        u = [2*(b-a) for a,b in zip(*sites[i])]
        v = [2*(b-a) for a,b in zip(*sites[h])]
        mean = F(0)
        for level in range(64):
            parity = int(level>=33)
            corner = balanced_layer_corner(parity,level-33*parity)
            for typ in range(8):
                if typ.bit_count()%2 != parity or (corner>>j)&1 != c:
                    continue
                bad = corner^typ
                ac = sites[i][(typ>>i)&1].count((bad>>i)&1)
                bc = sites[h][(typ>>h)&1].count((bad>>h)&1)
                mean += F((q-1)//64*ac*bc,q)
        corr = sum(z*sum(u[t]*v[(t+(h-i)*d)%q] for t in range(q)) for d,z in enumerate(k) if z)
        corr -= F(sum(k)*sum(u)*sum(v),q)
        flat = [b for shores in sites for bits in shores for b in bits]
        trials.append((flat, mean+(-1)**(1+c)*corr/4))
        assert mean >= F(7,64)*4*q*(q-1)
    actual = [0]*len(trials)
    for row in signed_rows(q,classes,mark_matching=False):
        for i,(word,_) in enumerate(trials):
            actual[i] += all(word[abs(lit)-1] == (lit<0) for lit in row)
    assert actual == [value for _,value in trials]
    return actual


def finite_certificate():
    q = 577
    classes = slope_classes(q)
    count = 4*q*(q-1)
    switch = Random(3532).getrandbits(6*q)
    threshold = 3*count//32
    norms = []
    for _,_,k in kernels(q,classes):
        for level in range(64):
            assert len({value for value,cl in zip(k,classes) if cl == level}) == 1
        trace = spectral_power_bound(k,16)
        ceiling = integral_norm_ceiling(trace,32)
        assert (ceiling-1)**32 < trace <= ceiling**32
        norms.append(ceiling)
    assert norms == [32,31,27,31,32,33]
    assert threshold + q == 7*count//64 - q*max(norms)-2*q
    seen = [bytearray(4*q*q) for _ in range(3)]
    degrees = [0]*(6*q)
    ones = [0]*(6*q)
    planted_bits = [(switch>>i)&1 for i in range(6*q)]
    matching_sites = set()
    rows = 0
    for row in signed_rows(q,classes,switch):
        relative = 0
        sites = []
        for j,lit in enumerate(row):
            site = abs(lit)-1
            relative |= ((lit<0)^planted_bits[site])<<j
            degrees[site] += 1
            ones[site] += lit>0
            sites.append(site-2*j*q)
        assert relative != 0
        if relative.bit_count()%2 == 0:
            assert not matching_sites.intersection(map(abs,row))
            matching_sites.update(map(abs,row))
        for marked,(a,b) in zip(seen,combinations(sites,2)):
            idx = a*(2*q)+b
            assert not marked[idx]
            marked[idx] = 1
        rows += 1
    assert rows == count and len(matching_sites) == 6*q
    assert set(degrees) == {2*(q-1)}
    for i,n in enumerate(ones):
        vote = planted_bits[i]^((i//q)&1)
        assert n != q-1 and int(n>q-1) == vote
    return rows,3*rows,threshold,[7*count//64-q*z-2*q for z in norms]


def asymptotic_constants():
    degree = 1536*128*128
    assert degree == 4*24*512**2
    assert F(127,128)*F(7,64)*F(8,9)-F(1,512)-F(1,degree) > F(3,32)
    # The ratio sqrt(q)/(q-1) decreases with q. Use a rational upper at the first prime.
    q = 65537
    root_bound = isqrt(q)+1
    assert F(7,64)-F(6*root_bound+2,4*(q-1))-F(1,128) > F(3,32)
    # The pinned color is balanced, and arbitrary free assignments can give all shore means.
    checked = 0
    for fractions in product(range(5),repeat=6):
        means = [1-F(fractions[i]+fractions[i+1],4) for i in (0,2,4)]
        total = 0
        for level in range(64):
            parity = int(level>=33)
            corner = balanced_layer_corner(parity,level-33*parity)
            for typ in range(8):
                if typ.bit_count()%2 != parity:
                    continue
                bad = typ^corner
                term = 1
                for j in range(3):
                    n = fractions[2*j+((typ>>j)&1)]
                    term *= n if (bad>>j)&1 else 4-n
                total += term
        assert F(total,256*64) >= F(7,64)*(1-means[0]*means[1]*means[2])
        checked += 1
    return checked


if __name__ == "__main__":
    print("signed convolution coordinates",convolution_checks(),flush=True)
    print("six literal loss contractions",grouped_covariances(),flush=True)
    print("actual rows, distinct site pairs, cutoff, certified six minima lower bounds",
          *finite_certificate(),flush=True)
    print("six-subclass fair-stub bounds",asymptotic_constants())
