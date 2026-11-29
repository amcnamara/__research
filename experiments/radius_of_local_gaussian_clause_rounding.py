"""Exact finite-shell certificates for the variable graph of a (D,3) factor tree."""

from fractions import Fraction


def continuants(degree, sector, dimension, shift):
    """Integers det(q J_j + p I) for each leading j-by-j shell matrix."""
    root = {"site": 0, "site ports": 1, "clause": 2, "clause ports": -1}[sector]
    p, q = shift.numerator, shift.denominator
    result = [1]
    if dimension:
        result.append(p + q*root)
    for j in range(1, dimension):
        edge_square = 2*degree if sector == "site" and j == 1 else 2*(degree-1)
        result.append((p+q)*result[-1] - edge_square*q*q*result[-2])
    return result


def shell_filter(degree, radius, shift):
    """Rational per-site coefficients solving the interior shifted equations."""
    coefficients = [Fraction(1)]
    if radius:
        coefficients.append(-Fraction(shift, 2*degree))
    while len(coefficients) <= radius:
        coefficients.append(-((1+shift)*coefficients[-1]+coefficients[-2])/(2*(degree-1)))
    return tuple(coefficients)


def signed_pair_correlation(degree, coefficients):
    """Correlation on a primal edge of the regular cover under a site filter."""
    b = 2*(degree-1)
    sizes = [1] + [2*degree*b**j for j in range(len(coefficients)-1)]
    mass = sum(n*x*x for n, x in zip(sizes, coefficients))
    diagonal = sum(n*x*x for n, x in zip(sizes[1:], coefficients[1:]))
    links = sum(n*x*y for n, x, y in zip(sizes[1:], coefficients, coefficients[1:]))
    return Fraction(diagonal+2*links, 2*degree*mass)
