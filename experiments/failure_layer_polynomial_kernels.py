"""Exact layer-hit optima for squares of labeled Bernoulli(1/8) polynomials."""

from fractions import Fraction
from itertools import islice
from math import comb, lcm

from polynomial_tilts_for_independent_clauses import draw_source, loss_weights


def _basis_rows(m, degree):
    """At loss s, yield coefficients through degree of (1-7z)^s (1+z)^(m-s)."""
    row = [comb(m, j) for j in range(degree+1)]
    yield row
    for _ in range(m):
        # (1+z) times the next row's polynomial equals (1-7z) times this one.
        new = [1]
        for j in range(1, degree+1):
            new.append(row[j]-7*row[j-1]-new[j-1])
        row = new
        yield row


def _kernel_scales(m, degree):
    norms = [comb(m, j)*7**j for j in range(degree+1)]
    denominator = lcm(*norms)
    return denominator, [denominator//norm for norm in norms]


def layer_optima(n, d):
    """Return (maximum hit probability, least maximizing contrast count) at each loss."""
    if not 0 <= d <= n:
        raise ValueError("need 0 <= d <= n")
    best = [(Fraction(0), 0)]*(n+1)
    for h in range(min(d, n//2)+1):
        m = n-2*h
        degree = min(d-h, m)
        denominator, scales = _kernel_scales(m, degree)
        for s, row in enumerate(_basis_rows(m, degree)):
            k = s+h
            diagonal = sum(scale*entry**2 for scale, entry in zip(scales, row))
            hit = Fraction(comb(m, s)*7**(m-s)*diagonal, 8**m*denominator)
            if hit > best[k][0]:
                best[k] = (hit, h)
    return tuple(best)


def _kernel_weights(n, d, k, h):
    if not (0 <= d <= n and 0 <= h <= min(d, k, n-k)):
        raise ValueError("invalid size, degree, target layer or contrast count")
    m = n-2*h
    degree = min(d-h, m)
    row = next(islice(_basis_rows(m, degree), k-h, None))
    _, scales = _kernel_scales(m, degree)
    coefficients = tuple(scale*entry for scale, entry in zip(scales, row))
    return (0,)*h + loss_weights(m, coefficients) + (0,)*h


def radialized_kernel(n, d, k, h):
    """Count distribution after uniformly permuting the h-pair kernel for layer k."""
    weights = _kernel_weights(n, d, k, h)
    total = sum(weights)
    return tuple(Fraction(weight, total) for weight in weights)


def draw_radialized_kernel(n, d, k, h, rng):
    """Return one original 3n-bit source word from the permutation mixture."""
    weights = _kernel_weights(n, d, k, h)
    return draw_source(n, weights, rng) if n else 0
