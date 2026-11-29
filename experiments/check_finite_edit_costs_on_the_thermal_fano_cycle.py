"""Replay the moderate-cost coefficients and finite cap certificates with rational arithmetic."""

from fractions import Fraction as F
from itertools import product as choices
from math import comb, isqrt, prod

from finite_edit_costs_on_the_thermal_fano_cycle import (
    GOOD, THIRDS, FiniteFanoCosts, adaptive_distance_tail, cap_probability, cutoff_histograms,
    directed_fraction, dyadic_ratio, grouped_cells, matrix_power, stationary_variances, trace,
    weight_matrix)
from optimal_cutoff_distances_on_fano_blocks import OPTIMAL, TAIL_COMPETITOR, finite_tail
from stitched_fano_source_transfer import StitchedSourceLaw, at_scale, fano_source
from thermal_distance_on_the_stitched_fano_cycle import floor_log2


def prefix_moments():
    cutoffs = cutoff_histograms()
    assert len(cutoffs) == 21 and sum(cutoffs.values()) == 2835
    tight = {}
    for hist, count in cutoffs.items():
        mean = sum(p*k/3 for k,p in hist)
        assert mean >= F(21,16)
        if mean == F(21,16):
            variance = sum(p*(F(k,3)-mean)**2 for k,p in hist)
            tight[variance] = count
    assert tight == {F(135,256):84, F(325,768):357}
    for m in range(1, 9):
        exact = finite_tail((OPTIMAL, TAIL_COMPETITOR), m)
        assert all(adaptive_distance_tail(m, b) == v for b, v in enumerate(exact))
    for m in (16, 64, 256):
        b = 21*m//16-isqrt(m)
        uniform = cap_probability((4,15,12,1), m, 0, b)
        assert uniform <= adaptive_distance_tail(m,b)
    return sum(cutoffs.values())


def two_block_transfer():
    _, rows = fano_source()
    checks = 0
    for decorated in (False, True):
        family = StitchedSourceLaw(rows, 2, 1, decorated, F(1,3))
        engines = family.bounds(112)
        cells = {key: prod(v**k for v,k in zip(family.h, counts))
                 for key, counts in family.counts.items()}
        for z in (F(1), F(3,4), F(7,8)):
            # Uniform rational scale removes negative powers before 16,384 literal products.
            weights = {k: z**k for k in set(THIRDS)}
            exact = sum(cells[x, (y>>2)&1]*cells[y, (x>>2)&1]*weights[THIRDS[x]]*weights[THIRDS[y]]
                        for x,y in choices(range(128), repeat=2))
            bounds = []
            for eng in engines:
                groups = grouped_cells(family, eng, lambda x,b: THIRDS[x])
                matrix = weight_matrix(groups, weights, eng.math)
                value = trace(matrix_power(matrix, 2, eng.math), eng.math)
                bounds.append(dyadic_ratio(value, (1, 0)))
            assert bounds[0] <= exact <= bounds[1] < bounds[0]*(1+F(1, 1 << 70))
            checks += 128**2
    return checks


def tilted_modes():
    checks = 0
    for laws in choices(((1,2,1), (4,15,12,1), (1,), (3,2)), repeat=4):
        coeff = [1]
        for weights in laws:
            mass = [0]*(len(coeff)+len(weights)-1)
            for i,p in enumerate(coeff):
                for j,q in enumerate(weights):
                    mass[i+j] += p*q
            coeff = mass
        assert all(coeff[j]**2 >= coeff[j-1]*coeff[j+1] for j in range(1,len(coeff)-1))
        total = sum(coeff)
        mode = coeff.index(max(coeff))
        for b,c in enumerate(coeff):
            z = F(coeff[b-1], c) if 0 < b < mode else F(b != 0)
            factors = prod(sum(p*z**j for j,p in enumerate(law))/sum(law) for law in laws)
            assert F(total, sum(coeff[:b+1])) <= len(coeff)*z**b/factors
            checks += 1
    return checks


def one_block_native(family):
    # Enumerate each possible uniform candidate and desired word on the actual native ring.
    lo, hi = family.lower, family.upper
    precision = 144
    scale = max(e+m.bit_length() for m,e in hi.initial())-precision
    weights = [[at_scale(eng.cell[y, (y>>2)&1], scale, up) for y in range(128)]
               for up,eng in enumerate((lo,hi))]
    pl = [F(w,sum(weights[1])) for w in weights[0]]
    ph = [F(w,sum(weights[0])) for w in weights[1]]
    checks = 0
    for b in range(8):
        delivered = F(sum(comb(7,j) for j in range(b+1)),128)
        if b == 7:
            exact_lo = exact_hi = F(1)
        else:
            exact_lo = F(0)
            exact_hi = sum(ph[x] for x in range(128) if x not in GOOD)/delivered
            for y in GOOD:
                other = [x for x in range(128) if (x^y).bit_count() > b]
                ql = pl[y]*delivered+sum(pl[x] for x in other)/128
                qh = ph[y]*delivered+sum(ph[x] for x in other)/128
                exact_lo += pl[y]**2/qh
                exact_hi += ph[y]**2/ql
        exact_lo = max(F(1),exact_lo)
        assert exact_lo <= exact_hi and exact_hi-exact_lo < F(1,1 << 50)
        assert family.moment_lower(1,b,F(7,8)) <= exact_hi
        assert family.distance_event_lower(1,b) <= exact_hi
        assert exact_lo <= min(family.transfer_upper(1,b),family.convolution_upper(1,b))
        checks += 128**2
    return checks


def run():
    print("Literal signed-cutoff checks",prefix_moments())
    print("Two-block weighted products",two_block_transfer())
    print("Independent lattice-mode certificates",tilted_modes())
    sizes = ((16,17,F(473,512)), (64,76,F(123,128)), (256,320,F(251,256)),
             (64,68,F(473,512)), (256,288,F(965,1024)), (1024,1248,F(497,512)))
    lower_sixteenths = (50, 53, 55, 128, 247, 249)
    upper_sixteenths = ((242, 222, 205, 325, 429, 415), (229, 221, 205, 323, 427, 415))
    for decorated, digits in [(False,98039156), (True,96335678)]:
        for precision in (80,112,144):
            v, vh, coeff = stationary_variances(decorated,precision)
            assert F(digits,10**8) < coeff.lo <= coeff.hi < F(digits+1,10**8)
            assert F(51,100) < v.lo and F(4,1000) < vh.lo <= vh.hi < F(9,1000)
        family = FiniteFanoCosts(decorated)
        print("Printer",int(decorated),"one-block cap comparison pairs",one_block_native(family))
        for i,(m,b,z) in enumerate(sizes):
            lower = max(family.moment_lower(m,b,z),family.distance_event_lower(m,b))
            upper = min(family.convolution_upper(m,b),family.transfer_upper(m,b))
            assert lower <= upper
            # Round mantissas first to keep logarithmic certificates small.
            l = dyadic_ratio(directed_fraction(lower,family.lower.math),(1,0))
            h = dyadic_ratio(directed_fraction(upper,family.upper.math),(1,0))
            limits = (floor_log2(l**16), floor_log2(h**16)+1)
            assert limits == (lower_sixteenths[i], upper_sixteenths[decorated][i])
            print(m,b,"log2 cost in sixteenths",*limits)


if __name__ == "__main__":
    run()
