"""Marginal-bias tradeoff for local Gaussian decoders of an actual perfect-word moment matrix."""

from fractions import Fraction as F
from math import acos, exp, pi, sqrt
from statistics import NormalDist

from mixed_nae_rounding_at_the_original_clause_cutoff import tri_bad_interval

NORMAL = NormalDist()
RHO = -1/3


def integrate(function, lo, hi, intervals=64):
    width = (hi-lo)/intervals
    total = function(lo)+function(hi)
    for j in range(1, intervals):
        total += (4 if j % 2 else 2)*function(lo+j*width)
    return total*width/3


def correlated_cdf(a, b):
    """Numerically integrate the bivariate Gaussian density derivative in its correlation."""
    def density(r):
        return exp(-(a*a-2*r*a*b+b*b)/(2*(1-r*r)))/(2*pi*sqrt(1-r*r))
    return NORMAL.cdf(a)*NORMAL.cdf(b) + integrate(density, 0, RHO)


def triangle_error(thresholds):
    a, b, c = thresholds
    return (1-sum(NORMAL.cdf(x) for x in thresholds)+correlated_cdf(a, b)
            +correlated_cdf(a, c)+correlated_cdf(b, c))


def optimal_triangle_error(bias):
    if not 0 <= bias <= 1:
        raise ValueError("the marginal spin bias must lie in [0,1]")
    if bias == 1:
        return 0.0
    t = NORMAL.inv_cdf((1+bias)/2)
    return triangle_error((-t, 0, t))


def small_bias_interval(bias):
    """Exact rational enclosure for the optimum, using a uniform small-bias derivative bound."""
    b = F(bias)
    if not 0 <= b <= F(1, 8):
        raise ValueError("the rational small-bias enclosure uses 0 ≤ b ≤ 1/8")
    lo, hi = tri_bad_interval(16)
    return (lo-F(88389, 10**6)*b*b/(1-F(8, 9)*b*b),
            hi-F(88388, 10**6)*b*b*(1-F(4, 9)*b*b))


def mixed_interval(density, bias):
    d, b = F(density), F(bias)
    lo, hi = small_bias_interval(b)
    return tuple((1-d)*e/2+d*(1-b)**3/8 for e in (lo, hi))


def critical_bias_interval(density, denominator=10**8):
    """Certify the threshold between failure and passage using integer grid comparisons."""
    d = F(density)
    def first_below(endpoint):
        a, c = 0, denominator//8
        while a < c:
            mid = (a+c)//2
            if mixed_interval(d, F(mid, denominator))[endpoint] < F(3, 32):
                c = mid
            else:
                a = mid+1
        return a
    return F(max(0, first_below(0)-1), denominator), F(first_below(1), denominator)


def gaussian_source_word(types, groups, bridges, bias, coins):
    """Attain the optimum internal law with per-type halfspaces; bridge outputs are fair."""
    if not 0 <= bias < 1:
        raise ValueError("use a bias in [0,1) for finite Gaussian thresholds")
    root = coins.randrange(2)
    t = NORMAL.inv_cdf((1+bias)/2)
    word = {}
    for kind, parts in zip(types, groups):
        a, b, c = (coins.gauss(0, 1) for _ in range(3))
        if kind == 3:
            projections = (a, -a/3+sqrt(8)*b/3, -a/3-sqrt(2)*b/3+sqrt(2/3)*c)
            bits = [int(x > threshold)^root for x, threshold in zip(projections, (-t, 0, t))]
        else:
            threshold = t if root else -t
            bits = [int(x > threshold)^root for x in (a, b, c)]
        for part, bit in zip(parts, bits):
            word.update(dict.fromkeys(part, bit))
    for _, _, z in bridges:
        word[z] = coins.randrange(2)
    return word
