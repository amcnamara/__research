"""Exact loss thresholds and radial draws for squared polynomials of OR failure bits."""

from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from math import comb, lcm


def leading_determinants(n, degree, scale, center):
    """Leading minors of scale times the compressed 8V matrix minus center times I."""
    if n < 1 or not 0 <= degree <= n or scale < 1:
        raise ValueError("need positive size and scale, and a degree between zero and n")
    previous, current = 1, scale*n-center
    yield current
    for j in range(1, degree+1):
        diagonal = scale*(n+6*j)-center
        edge_square = 7*scale**2*j*(n-j+1)
        previous, current = current, diagonal*current-edge_square*previous
        yield current


def below(n, degree, cutoff):
    """Whether the least mean is strictly below an exact rational cutoff."""
    cutoff = Fraction(cutoff)
    minors = leading_determinants(n, degree, cutoff.denominator, 8*cutoff.numerator)
    return any(value < 0 for value in minors)


def first_passing_degree(n):
    """The least polynomial degree attaining a mean strictly below 3n/32."""
    minors = leading_determinants(n, n, 4, 3*n)
    return next(j for j, value in enumerate(minors) if value < 0)


def minimum_interval(n, degree, precision):
    """A rational bracket of width at most precision for the optimal labeled mean."""
    precision = Fraction(precision)
    if n < 1 or not 0 <= degree <= n or precision <= 0:
        raise ValueError("invalid size, degree or precision")
    lower, upper = Fraction(0), Fraction(n, 8)
    if degree == 0:
        return upper, upper
    if degree == n:
        return lower, lower
    while upper-lower > precision:
        mid = (upper+lower)/2
        if below(n, degree, mid):
            upper = mid
        else:
            lower = mid
    return lower, upper


def strict_witness(n):
    """Integer coefficients in the elementary symmetric polynomials of 1-8I_i."""
    degree = first_passing_degree(n)
    coeffs = [Fraction(1)]
    previous = 0
    for j in range(degree):
        current = coeffs[-1]
        coeffs.append(((n+24*j)*current-4*j*previous)/(28*(n-j)))
        previous = current
    # Minimize the final diagonal quadratic. This also treats an exact zero
    # at the previous degree, when the last coefficient from the recurrence vanishes.
    coeffs[-1] = 4*degree*coeffs[-2]/(n+24*degree)
    denominator = lcm(*(x.denominator for x in coeffs))
    return tuple(int(denominator*x) for x in coeffs)


def amplitude(n, loss, coefficients):
    """Evaluate the integer radial polynomial on any word with the given loss."""
    if not 0 <= loss <= n or not 1 <= len(coefficients) <= n+1:
        raise ValueError("invalid loss or polynomial length")
    previous, current = 0, 1
    result = coefficients[0]
    for j, coeff in enumerate(coefficients[1:]):
        step = (n+6*j-8*loss)*current-7*(n-j+1)*previous
        previous, current = current, step//(j+1)
        result += coeff*current
    return result


def loss_weights(n, coefficients):
    """Integer unnormalized loss masses for a supplied integer radial amplitude."""
    return tuple(comb(n,k)*7**(n-k)*amplitude(n,k,coefficients)**2 for k in range(n+1))


def draw_source(n, weights, rng):
    """Sample the tilted source, returning a Boolean word on n disjoint positive triples."""
    if n < 1 or len(weights) != n+1 or any(w < 0 for w in weights):
        raise ValueError("invalid loss weights")
    cumulative = list(accumulate(weights))
    if cumulative[-1] == 0:
        raise ValueError("the amplitude vanishes everywhere")
    k = bisect_right(cumulative, rng.randrange(cumulative[-1]))
    failures = set(rng.sample(range(n), k))
    return sum(rng.randrange(1,8) << (3*i) for i in range(n) if i not in failures)
