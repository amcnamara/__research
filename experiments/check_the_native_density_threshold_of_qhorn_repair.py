"""Exact Poisson enclosure for the returned q-Horn chart on the attached parity cells."""

from fractions import Fraction as F
from functools import cache
from math import factorial

from projected_clause_labels_on_the_compact_sat_source import gain_coefficients, moment_terms, tuple_price_enclosure


H, COEFFICIENTS = gain_coefficients()
D = F(44814046060476615, 2**58)
A = F(17, 25)
CAP = 60
CUTOFF = F(3, 32)
PRINT_ERROR = F(32, 2**25)


def dyadic(value, upper, bits=120):
    scale = 1 << bits
    num = value.numerator*scale
    return F(-((-num)//value.denominator) if upper else num//value.denominator, scale)


def exp_minus(value):
    x = value/32
    assert 0 <= x < 1
    total = term = F(1)
    for j in range(1, 52):
        term *= -x/j
        total += term
    return dyadic(dyadic(total, False)**32, False), dyadic(dyadic(total-term, True)**32, True)


@cache
def gains():
    result = [F(0) for _ in range(CAP+1)]
    for j, gain in enumerate(COEFFICIENTS, 1):
        denominator = 5**(2*j)
        terms = []
        for multiplier, p in moment_terms((0, 1, 0), j):
            n = p*denominator
            assert n.denominator == 1
            terms.append((multiplier, int(n)))
        for d in range(CAP+1):
            moment = F(sum(m*power**d for m, power in terms), denominator**d)
            result[d] += gain*moment
    assert result[0] == H and all(a > b >= 0 for a, b in zip(result, result[1:]))
    assert all(x <= D*A**d for d, x in enumerate(result))
    return result


def limiting_price(mean):
    low_exp, high_exp = exp_minus(mean)
    weighted = sum(price*mean**d/factorial(d) for d, price in enumerate(gains()))
    return H-high_exp*weighted-D*A**(CAP+1), H-low_exp*weighted


def binomial_error(mean, minimum=10000):
    """Bound the gain error for every u >= minimum using finite Poisson likelihood ratios."""
    assert minimum > max(CAP, mean)
    upper = exp_minus(mean)[1]
    error = F(0)
    for d in range(CAP+1):
        leading = abs(d-(d-mean)**2)/(2*minimum)
        remainders = (d*mean**2/2 + mean**3/(3*(1-mean/minimum))
                      + F((d-1)*d*(2*d-1), 12)/(1-F(CAP, minimum)))/minimum**2
        radius = leading+remainders
        assert radius < 1
        error += upper*(mean*A)**d/factorial(d)*radius/(1-radius)
    return D*(error+2*A**(CAP+1))


def controls():
    left, right = F(215700, 10000), F(215701, 10000)
    assert limiting_price(left)[1] < CUTOFF < limiting_price(right)[0]
    safe, failed = F(2154, 100), F(2160, 100)
    measures = []
    for mean, good in ((safe, True), (failed, False)):
        lo, hi = limiting_price(mean)
        error = binomial_error(mean)
        assert error < F(44, 10**8)
        if good:
            assert hi+error+PRINT_ERROR < CUTOFF
        else:
            assert lo-error-PRINT_ERROR > CUTOFF
        for u in (10000, 10001, 100000, 10**9):
            # Supply the exact rational defective-site fraction to the existing finite price.
            defective_fraction = mean/u
            k, n = defective_fraction.numerator, defective_fraction.denominator
            finite_lo, finite_hi = tuple_price_enclosure((n-k, k, 0), u, precision=42)
            assert lo-error <= finite_lo <= finite_hi <= hi+error
        measures.append((float(mean), float(lo-CUTOFF), float(hi-CUTOFF), float(error)))
    return (float(left), float(right)), measures


if __name__ == "__main__":
    print("Certified limiting density crossing and uniform finite-repetition cost margins", controls())
