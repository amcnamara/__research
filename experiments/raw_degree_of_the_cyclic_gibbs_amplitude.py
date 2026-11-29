"""Projected positive Gibbs amplitudes and rational raw-degree certificates."""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt

from perfect_fano_winding import integer_weights
from projected_markov_words_on_the_sliding_cycle import ProjectedMarkovCycle
from projected_subcubes_on_the_sliding_cycle import NativeSlidingCycle


class ProjectedGibbsCycle(NativeSlidingCycle):
    def __init__(self, n, degree, decorated=False):
        super().__init__(n, degree, decorated)
        extra = max(0, *(h.denominator.bit_length()-h.numerator.bit_length()+2
                         for h in self.heights))
        bits = 4*n+4+extra
        # All four rational roots have relative error below 2**(-4*n).
        self.roots = tuple(F(isqrt((h.numerator << (2*bits))//h.denominator), 1 << bits)
                           for h in self.heights)
        rows = tuple(tuple(self.roots[s.bit_count()+bit] for bit in (0, 1)) for s in range(4))
        self.projection = ProjectedMarkovCycle(n, degree, rows)

    def draw_raw(self, rng):
        return self.projection.draw(rng)

    def raw_atom(self, word):
        return self.projection.atom(word)


def primitive_heights(heights):
    integers = integer_weights(heights)
    common = gcd(*integers)
    return tuple(h//common for h in integers)


def kinetic_boundaries(heights, length=17):
    """Enclose central Fourier energy under every four-bit exterior of an odd interval."""
    if length < 5 or length % 2 != 1:
        raise ValueError("expected an odd interval with a complete central five-site window")
    h = primitive_heights(heights)
    sides = []
    for seam in range(4):
        state = [int(s == seam) for s in range(4)]
        for _ in range((length-5)//2+2):
            following = [0]*4
            for s, w in enumerate(state):
                for bit in (0, 1):
                    following[2*(s % 2)+bit] += w*h[s.bit_count()+bit]
            state = following
        sides.append(state)
    results = []
    for left, right in product(sides, repeat=2):
        total = geom_lo = geom_hi = 0
        for a, b, d, e in product((0, 1), repeat=4):
            w0, w1 = (h[a+b+c]*h[b+c+d]*h[c+d+e] for c in (0, 1))
            mass = left[2*a+b]*right[2*e+d]
            root = isqrt(w0*w1)
            total += mass*(w0+w1)
            geom_lo += mass*root
            geom_hi += mass*(root+int(root*root != w0*w1))
        results.append((F(1, 2)-F(geom_hi, total), F(1, 2)-F(geom_lo, total)))
    return results


def perron_interval(heights, fugacity, places=10**8):
    """Collatz bounds for the pair transfer divided by the all-true height."""
    h = primitive_heights(heights)
    factors = (fugacity.numerator, fugacity.denominator)

    def apply(v):
        return [sum(factors[c]*h[s.bit_count()+c]*v[2*(s % 2)+c] for c in (0, 1))
                for s in range(4)]

    v = [1]*4
    for _ in range(16):
        v = apply(v)
    ratios = [F(w, u*h[3]*fugacity.denominator) for w, u in zip(apply(v), v)]
    lo, hi = min(ratios), max(ratios)
    lower = lo.numerator*places//lo.denominator
    upper = -((-hi.numerator*places)//hi.denominator)
    return F(lower, places), F(upper, places)


def tilt_certificate(heights, r, z, degree_fraction, norm_upper, gain):
    """Certify the full-moment exponential base using rational 4-state and 2-state bounds."""
    _, base = perron_interval(heights, F(1))
    shifted, _ = perron_interval(heights, r)
    a, b = (1+z)/2, (1-z)/2
    assert norm_upper > a and (norm_upper-a)*(norm_upper-a*r*r) > (b*r)**2
    p, q = degree_fraction.numerator, degree_fraction.denominator
    assert (shifted/base)**(2*q)*z**p > (gain*norm_upper)**q
    return shifted, base
