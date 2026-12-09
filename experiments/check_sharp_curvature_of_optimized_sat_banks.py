"""Literal mixed derivatives, full bank-count orbits, and the degree in the compiler."""

from fractions import Fraction
from itertools import product
from math import comb

import numpy as np

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE


def negative_radius(b, precision=80):
    def cubic(x):
        return (x - 2 * b + 2) * (x * x - 1) - 2 * b * x

    low, high = Fraction(2 * b - 1), Fraction(2 * b + 1)
    assert cubic(low) < 0 < cubic(high)
    for _ in range(precision):
        middle = (low + high) / 2
        if cubic(middle) <= 0:
            low = middle
        else:
            high = middle
    return low, high


class LiteralHessian:
    def __init__(self, b):
        self.bits = np.array([1 << i for i in range(4 * b)], dtype=np.uint64)
        self.bank = np.uint64(sum(1 << (2 * j) for j in range(b)))
        self.other_bank = self.bank << np.uint64(2 * b)

    def cost(self, words):
        critical = words & (words >> np.uint64(1))
        left = np.bitwise_count(critical & self.bank)
        right = np.bitwise_count(critical & self.other_bank)
        return np.minimum(left, right).astype(np.int16)

    def at(self, word):
        x = np.uint64(word)
        signs = np.where(x & self.bits, -1, 1)
        once = x ^ self.bits
        scores = self.cost(once)
        twice = self.cost(once[:, None] ^ self.bits[None, :])
        mixed = (twice - scores[:, None] - scores[None, :] + self.cost(x)) * np.outer(signs, signs)
        np.fill_diagonal(mixed, 0)
        return mixed


def bank_types(b):
    for active in range(b + 1):
        for half in range(b - active + 1):
            full_mask = (1 << (2 * active)) - 1
            yield full_mask | sum(1 << (2 * j) for j in range(active, active + half))


def check():
    corners = orbits = 0
    for b in [1, 2, 3, 4, 5, 6, 15]:
        hessian = LiteralHessian(b)
        expected = float(negative_radius(b)[0])
        lowest, highest, largest_row = 0.0, 0.0, 0
        reps = tuple(left | (right << (2 * b)) for left, right in product(bank_types(b), repeat=2))
        for word in reps:
            h = hessian.at(word)
            largest_row = max(largest_row, int(np.sum(np.abs(h), axis=1).max()))
            eigenvalues = np.linalg.eigvalsh(h)
            lowest = min(lowest, float(eigenvalues[0]))
            highest = max(highest, float(eigenvalues[-1]))
        assert largest_row == 2 * b + 1
        assert abs(lowest + expected) < 1e-10 and abs(highest - (2 * b + 1)) < 1e-10
        orbits += len(reps)
        if b <= 3:
            for word in range(1 << (4 * b)):
                h = hessian.at(word)
                ev = np.linalg.eigvalsh(h)
                assert ev[0] >= lowest - 1e-10 and ev[-1] <= highest + 1e-10
                corners += 1
    b = 15
    common = [comb(b, k) * 3 ** (b - k) for k in range(b + 1)]
    mu = Fraction(sum(min(i, j) * x * y for i, x in enumerate(common)
                      for j, y in enumerate(common)), 4 ** (2 * b))
    target = Fraction(45, 16)
    lo, hi = negative_radius(b)
    def pure(radius, degree):
        return mu - b * radius / (2 * degree)

    assert pure(hi, DEGREE) > Fraction(281705929268, 10 ** 11)
    assert pure(lo, DEGREE) < Fraction(281705929269, 10 ** 11)
    threshold = 1 + int(b * hi / (2 * (mu - target)))
    assert threshold == 47132 and pure(lo, threshold - 1) < target < pure(hi, threshold)
    # Check the joint floor without rounding down a square root via binary floating point.
    assert (b * hi) ** 2 < (4 * mu) ** 2 * DEGREE
    for bound, sign in [(Fraction(281413886177, 10 ** 11), 1),
                        (Fraction(281413886178, 10 ** 11), -1)]:
        assert ((mu - bound) ** 2 * DEGREE > (2 * mu) ** 2) == (sign == 1)
    print('Literal corners, distinct signed-gauge invariant count representatives', corners, orbits)
    print('Registered degree, negative curvature modulus, pure lower, first sufficient integer degree',
          DEGREE, float(lo), float(pure(hi, DEGREE)), threshold)


if __name__ == '__main__':
    check()
