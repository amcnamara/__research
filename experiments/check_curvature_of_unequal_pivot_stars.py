"""Exact finite checks of the unequal pivot-star price and its tangent."""

from fractions import Fraction
from itertools import product
from math import comb, gcd


def conditional_prices(a, b):
    """Bernstein coefficients of H, by conditioning on the total successes."""
    result = []
    for total in range(a + b + 1):
        count = sum(
            min(i, total - i) * comb(a, i) * comb(b, total - i)
            for i in range(max(0, total - b), min(a, total) + 1)
        )
        result.append(Fraction(count, comb(a + b, total)))
    return result


def curvature_from_prices(prices):
    """Coefficients of (1+x)^(N-2) H''(x/(1+x))."""
    n = len(prices) - 1
    result = []
    for j in range(n - 1):
        diff = prices[j + 2] - 2 * prices[j + 1] + prices[j]
        entry = diff * n * (n - 1) * comb(n - 2, j)
        assert entry.denominator == 1
        result.append(entry.numerator)
    return result


def curvature_from_ties(a, b):
    n = a + b
    result = [0] * (n - 1)
    g = []
    for j in range(a):
        c = comb(a - 1, j) * comb(b - 1, j)
        g.append(Fraction(c, j + 1))
        result[2 * j] = 2 * a * b * c
        if n - 2 - 2 * j:
            odd = -a * b * g[j] * (n - 2 - 2 * j)
            assert odd.denominator == 1
            result[2 * j + 1] = odd.numerator
    for j, (left, right) in enumerate(zip(g, g[1:] + [0])):
        assert (j + 1) * (j + 2) * right == (a - 1 - j) * (b - 1 - j) * left
    return result


def primitive(poly):
    """Remove zeros and common positive content without changing the sign."""
    while poly and poly[-1] == 0:
        poly.pop()
    if not poly:
        return []
    content = gcd(*poly)
    return [c // content for c in poly]


def negative_remainder(left, right):
    """Compute a positive multiple of the negative Euclidean remainder."""
    divisor = right if right[-1] > 0 else [-c for c in right]
    remainder = left.copy()
    while len(remainder) >= len(divisor):
        offset = len(remainder) - len(divisor)
        lead = remainder[-1]
        remainder = [c * divisor[-1] for c in remainder]
        for j, c in enumerate(divisor):
            remainder[offset + j] -= lead * c
        remainder = primitive(remainder)
    return [-c for c in remainder]


def changes(values):
    signs = [x > 0 for x in values if x]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def positive_roots(poly):
    seq = [primitive(poly.copy())]
    derivative = primitive([j * c for j, c in enumerate(seq[0]) if j])
    if derivative:
        seq.append(derivative)
        while remainder := negative_remainder(seq[-2], seq[-1]):
            seq.append(remainder)
    assert seq[0][0]
    return changes([p[0] for p in seq]) - changes([p[-1] for p in seq])


def evaluate(poly, x):
    total = 0
    for c in reversed(poly):
        total = total * x + c
    return total


def check_shifted_equation(a, b):
    """Evaluate z U' directly by the variance under weights g_j z^j."""
    n = a + b
    d = b - a
    lam = Fraction(n, 2)
    g = [Fraction(comb(a - 1, j) * comb(b - 1, j), j + 1) for j in range(a)]
    for p in (Fraction(1, 7), Fraction(1, 4), Fraction(2, 3), Fraction(7, 8)):
        q = 1 - p
        z = (p / q) ** 2
        weights = [c * z**j for j, c in enumerate(g)]
        mean = sum(j * c for j, c in enumerate(weights)) / sum(weights)
        second = sum(j * j * c for j, c in enumerate(weights)) / sum(weights)
        z_u_prime = second - mean**2 - lam * p * q / 2
        u = 1 + mean - lam * p
        constant = p * (n * q - d * d * p) / (4 * (1 - 2 * p))
        linear = -(1 + (n - 2) * z) / (1 - z) - 2 * (lam * p - 1)
        assert z_u_prime == constant + linear * u - u**2


def bernstein_split(values, p):
    left, right = [values[0]], [values[-1]]
    while len(values) > 1:
        values = [(1 - p) * x + p * y for x, y in zip(values, values[1:])]
        left.append(values[0])
        right.append(values[-1])
    return left, right[::-1]


def tangent_checks(prices, cap):
    n = len(prices) - 1
    t = Fraction(1, 4)
    _, right = bernstein_split(prices, t)
    value = right[0]
    slope = n * (right[1] - value) / (1 - t)
    gaps = [b - value - slope * (Fraction(i, n) - t) for i, b in enumerate(prices)]
    left, right = bernstein_split(gaps, t)
    if cap < 1:
        right, _ = bernstein_split(right, (cap - t) / (1 - t))
    return right[-1], min(left + right) >= 0


def run():
    word_count = 0
    for n in range(2, 12):
        for a in range(1, n // 2 + 1):
            totals = [0] * (n + 1)
            for bits in product((0, 1), repeat=n):
                totals[sum(bits)] += min(sum(bits[:a]), sum(bits[a:]))
                word_count += 1
            assert [Fraction(v, comb(n, k)) for k, v in enumerate(totals)] == conditional_prices(a, n - a)

    root_cases = 0
    midpoint_equalities = []
    for n in range(2, 65):
        for a in range(1, n // 2 + 1):
            b = n - a
            d = b - a
            curve = curvature_from_prices(conditional_prices(a, b))
            assert curve == curvature_from_ties(a, b)
            assert positive_roots(curve) == int(d > 0)
            check_shifted_equation(a, b)
            midpoint = sum(curve)
            if d * d == n:
                assert midpoint == 0
                midpoint_equalities.append((a, b))
            else:
                assert midpoint * (n - d * d) > 0
                if d:
                    other = evaluate(curve, Fraction(n, d * d))
                    assert midpoint * other < 0
            root_cases += 1

    half = Fraction(1, 2)
    one = Fraction(1)
    minima = {29: (11, 12), 30: (11, 13), 31: (12, 13)}
    fence_cases = 0
    for n, limits in minima.items():
        for cap, limit in zip((half, one), limits):
            for a in range(1, n // 2 + 1):
                gap, two_nets = tangent_checks(conditional_prices(a, n - a), cap)
                assert (gap >= 0) == two_nets == (a >= limit)
                fence_cases += 1
    assert tangent_checks(conditional_prices(11, 19), half)[0] == Fraction(884905393090891, 576460752303423488)
    assert tangent_checks(conditional_prices(2, 6), one)[0] == -Fraction(2187, 32768)
    assert tangent_checks(conditional_prices(1, 4), one) == (0, True)
    print(f"{word_count} literal words, {root_cases} Sturm counts and coefficient identities")
    print(f"{4 * root_cases} evaluations of the shifted differential equation")
    print(f"{len(midpoint_equalities)} midpoint equalities through total 64: {midpoint_equalities}")
    print(f"{fence_cases} exact endpoint and two-interval tangent classifications: {minima}")


if __name__ == "__main__":
    run()
