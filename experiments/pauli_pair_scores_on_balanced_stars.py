"""Trace and finite-distribution certificates for a full Pauli parity at every balanced star."""

from fractions import Fraction
from math import comb

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    COST_TILT, COUNT_TILT, DEGREE, PRE_JOIN_FRACTION, log_bounds
)


def bank_weights(size, p, count_tilt):
    """Weights indexed by the number of doubly false pairs, including the false-bit tilt."""
    critical = p * count_tilt**2
    other = p + (1 - 2*p) * count_tilt
    return [comb(size, j) * critical**j * other**(size-j) for j in range(size+1)]


def conditional_score(size, bias, *, tilted=False):
    u = COUNT_TILT if tilted else Fraction(1)
    left = bank_weights(size, (1+bias)/4, u)
    right = bank_weights(size, (1-bias)/4, u)
    if tilted:
        costs = [COST_TILT**k / u**(2*size) for k in range(size+1)]
    else:
        costs = [Fraction(k, 2*size) for k in range(size+1)]
    return sum(a*b*costs[min(i,j)] for i,a in enumerate(left) for j,b in enumerate(right))


def even_score_coefficients(size, *, tilted=False):
    """Newton interpolation of the degree-size polynomial in the squared pair bias."""
    points = [Fraction(j, size) for j in range(size+1)]
    xs = [t*t for t in points]
    differences = [conditional_score(size, t, tilted=tilted) for t in points]
    result = [Fraction(0)] * len(xs)
    basis = [Fraction(1)]
    for depth, x in enumerate(xs):
        for i, coefficient in enumerate(basis):
            result[i] += differences[0] * coefficient
        differences = [(b-a)/(xs[j+depth+1]-xs[j])
                       for j,(a,b) in enumerate(zip(differences, differences[1:]))]
        basis = [b-x*a for a,b in zip(basis+[0],[0]+basis)]
    return result


def bernstein(coefficients):
    degree = len(coefficients) - 1
    return [sum(coefficients[j]*Fraction(comb(i,j),comb(degree,j)) for j in range(i+1))
            for i in range(degree+1)]


def squared_bias_bound(qubits):
    d = 1 << qubits
    return Fraction(4, d)


def conditioning_price(indices, size=15):
    """A bank has 2*size rows, with independent left and right index samplings."""
    return Fraction(2*comb(2*size,2),indices)


def native_lower(qubits, indices, mean, price):
    return mean - price*squared_bias_bound(qubits) - conditioning_price(indices)/2


def degree_rate(qubits, indices, baseline, price):
    tilted = (baseline + price*squared_bias_bound(qubits)
              + COUNT_TILT**30*conditioning_price(indices))
    low_z, _ = log_bounds(COST_TILT)
    _, high_mass = log_bounds(tilted)
    _, high_two = log_bounds(Fraction(2))
    return 30*PRE_JOIN_FRACTION*low_z - high_mass - 60*high_two/DEGREE
