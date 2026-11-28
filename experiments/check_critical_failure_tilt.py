"""Rational finite-layer checks for the full failure-law degree threshold."""

from fractions import Fraction as F
from math import comb, isqrt


def sqrt_bounds(value, bits=104):
    """Outward rational bounds on a nonnegative square root."""
    scale = 1 << bits
    numerator = isqrt(value.numerator * scale**2 // value.denominator)
    lo = F(numerator, scale)
    hi = lo if lo**2 == value else F(numerator + 1, scale)
    assert lo**2 <= value <= hi**2
    return lo, hi


def pgf_from_point_basis(n, k, a, b2, e):
    return sum(
        comb(k, h) * comb(n - k, h) * b2**h * a ** (n - k - h) * e ** (k - h)
        for h in range(min(k, n - k) + 1)
    )


def radial_degree_weights(n, k):
    # Degree-j coefficient of (1-7z)^k (1+z)^(n-k), in the p=1/8 basis.
    b = F(comb(n, k) * 7 ** (n - k), 8**n)
    result = []
    for j in range(n + 1):
        coefficient = sum(
            (-7) ** h * comb(k, h) * comb(n - k, j - h)
            for h in range(max(0, j - (n - k)), min(j, k) + 1)
        )
        result.append(b * F(coefficient**2, comb(n, j) * 7**j))
    assert sum(result) == 1
    return result


def check_matched_tilt(n, k, a, b2, e, pgf):
    if k == 0 or k == n:
        # The infimum is reached as y goes to zero or infinity, respectively.
        assert pgf == (a if k == 0 else e) ** n
        return
    ratio2 = F(k, n - k)
    # Substituting v=B*y*R removes both square roots from the Perron equation.
    linear = b2 * (1 - ratio2)
    disc = linear**2 + 4 * e * a * b2 * ratio2
    lo, hi = sqrt_bounds(disc)
    v_lo = (lo - linear) / (2 * e)
    v_hi = (hi - linear) / (2 * e)
    assert v_lo > 0
    y2_lo = v_lo**2 / (b2 * ratio2)
    y2_hi = v_hi**2 / (b2 * ratio2)
    # lambda=a+v. The lower bound uses the binomial mode's 1/(n+1) bound.
    assert (a + v_hi) ** n <= (n + 1) * pgf * y2_lo**k
    assert pgf * y2_hi**k <= (a + v_lo) ** n


def perron_bounds(a, b2, e, y):
    trace = a + e * y**2
    disc = (a - e * y**2) ** 2 + 4 * b2 * y**2
    lo, hi = sqrt_bounds(disc)
    return (trace + lo) / 2, (trace + hi) / 2


def check(n_max=20):
    counts = dict(shells=0, endpoints=0, arbitrary_tilts=0, weighted_moments=0)
    p = F(1, 8)
    q = F(1, 24)
    for n in range(2, n_max + 1):
        weight_by_layer = [radial_degree_weights(n, k) for k in range(n + 1)]
        for z in (F(1, 8), F(3, 7), F(7, 8)):
            a = 1 - p + p * z
            b2 = p * (1 - p) * (1 - z) ** 2
            e = p + (1 - p) * z
            pgfs = []
            for k, weights in enumerate(weight_by_layer):
                pgf = pgf_from_point_basis(n, k, a, b2, e)
                assert pgf == sum(weight * z**j for j, weight in enumerate(weights))
                check_matched_tilt(n, k, a, b2, e, pgf)
                pgfs.append(pgf)
                counts["shells"] += 1
                counts["endpoints"] += int(k in (0, n))
            for y in (F(1, 4), F(4, 5), F(1), F(6, 5), F(3)):
                lam_lo, lam_hi = perron_bounds(a, b2, e, y)
                for k, pgf in enumerate(pgfs):
                    assert pgf * y ** (2 * k) <= lam_lo**n
                    counts["arbitrary_tilts"] += 1
                # Independent finite weighted-CS check on the uniform mixture
                # of normalized individual degree basis vectors j=0,...,d.
                d = n // 3
                cost = F(0)
                for k, weights in enumerate(weight_by_layer):
                    proposal = sum(weights[: d + 1]) / (d + 1)
                    target = comb(n, k) * q**k * (1 - q) ** (n - k)
                    cost += target**2 / proposal
                assert cost * lam_hi**n >= z**d * (1 - q + q * y) ** (2 * n)
                counts["weighted_moments"] += 1
    return counts


if __name__ == "__main__":
    print(check())
