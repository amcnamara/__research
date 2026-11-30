"""Enclose the Poisson limit of the native price when the parent misses one or a sparse set of clauses."""

from collections import defaultdict
from fractions import Fraction
from functools import cache

from projected_clause_labels_on_the_compact_sat_source import gain_coefficients, moment_terms, power_enclosure


@cache
def sparse_coefficients():
    h, gains = gain_coefficients()
    terms = defaultdict(Fraction)
    for j, gain in enumerate(gains, 1):
        for multiplicity, collision in moment_terms((0, 0, 1), j):
            terms[1-collision] -= gain*multiplicity
    return h, {rate: coeff for rate, coeff in terms.items() if coeff}


def sparse_price(rate, precision=45):
    """Limit for u times the failed-parent fraction tending to rate."""
    rate = Fraction(rate)
    if rate < 0:
        raise ValueError("the scaled error rate must be nonnegative")
    h, terms = sparse_coefficients()
    mass = sum(map(abs, terms.values()))
    largest = max(1, -(-rate.numerator//rate.denominator))
    bits = precision+(-(-mass.numerator//mass.denominator)).bit_length()+2*largest.bit_length()+6
    steps = 1 << bits
    lo = hi = h
    for p, coeff in terms.items():
        x = rate*p/(12*steps)
        low = power_enclosure(1-x, steps, 2*bits+7)[0]
        high = power_enclosure(1/(1+x), steps, 2*bits+7)[1]
        lo += min(coeff*low, coeff*high)
        hi += max(coeff*low, coeff*high)
    if hi-lo >= Fraction(1, 1 << precision):
        raise ArithmeticError("the exponential enclosure did not meet the requested tolerance")
    return lo, hi
