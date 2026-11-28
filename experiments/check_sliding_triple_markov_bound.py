"""Finite certificates for hard raw Fourier degree on the sliding OR cycle."""

from fractions import Fraction
from itertools import product
from math import isqrt, prod, sqrt


GAP = Fraction(3, 32)
ZERO = Fraction(927, 2000)
AFTER_ZERO = Fraction(4497, 10000)
AFTER_ONE = ZERO * (1 - AFTER_ZERO) / (1 - ZERO)


def check_four_site_bound():
    coupling = Fraction(1, 4)
    degree = Fraction(67, 50000)
    matrix = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    for word, row in enumerate(matrix):
        losses = ((word & 7) == 0) + ((word >> 1) == 0)
        row[word] = 3 + coupling * losses - 2 * coupling * GAP - 6 * degree
        for site, multiplicity in enumerate((1, 2, 2, 1)):
            row[word ^ (1 << site)] = -Fraction(multiplicity, 2)
    pivots = []
    for j in range(16):
        pivot = matrix[j][j]
        assert pivot > 0
        pivots.append(pivot)
        for k in range(j + 1, 16):
            for l in range(j + 1, 16):
                matrix[k][l] -= matrix[k][j] * matrix[j][l] / pivot
    return len(pivots), float(min(pivots))


def sqrt_lower(value):
    scale = 10**12
    return Fraction(isqrt(value.numerator * scale**2 // value.denominator), scale)


def check_markov_certificate():
    p, a, b = ZERO, AFTER_ZERO, AFTER_ONE
    assert p * a + (1 - p) * b == p
    overlap = sqrt_lower(a * b) + sqrt_lower((1 - a) * (1 - b))
    cost_upper = Fraction(1, 2) - sqrt_lower(p * (1 - p)) * overlap**2
    loss_upper = p * a**2 + Fraction(2, 512) * (p**2 * a - p * a**2)
    assert p >= a and loss_upper < GAP
    assert cost_upper < Fraction(1, 600)
    return float(loss_upper), float(cost_upper)


def check_literal_blocks():
    p, a, b = ZERO, AFTER_ZERO, AFTER_ONE
    initial = (p, 1 - p)
    transition = ((a, 1 - a), (b, 1 - b))
    overlap = sqrt(a * b) + sqrt((1 - a) * (1 - b))
    site_checks = 0
    word_checks = 0
    for size in range(3, 10):
        weights = {
            word: initial[word[0]]
            * prod(transition[u][v] for u, v in zip(word, word[1:]))
            for word in product(range(2), repeat=size)
        }
        assert sum(weights.values()) == 1
        for j in range(size - 2):
            assert sum(w for x, w in weights.items() if x[j:j + 3] == (0, 0, 0)) == p * a**2
        for j in range(size):
            measured = sum(
                sqrt(w * weights[x[:j] + (1 - x[j],) + x[j + 1:]])
                for x, w in weights.items()
            )
            neighbors = 1 if j in (0, size - 1) else 2
            assert abs(measured - 2 * sqrt(p * (1 - p)) * overlap**neighbors) < 1e-12
            site_checks += 1
        word_checks += len(weights)
    return word_checks, site_checks


if __name__ == "__main__":
    print("Positive rational pivots and smallest pivot", *check_four_site_bound())
    print("Certified upper loss and degree densities", *check_markov_certificate())
    print("Literal block words and one-site overlaps", *check_literal_blocks())
