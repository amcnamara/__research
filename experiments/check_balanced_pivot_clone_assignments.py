"""Independent collision and cutoff checks for the balanced-pivot working paper."""

from fractions import Fraction
from itertools import permutations, product
from math import comb, perm


def accepted_injections(cells):
    """Two critical rows need x0, y0, x1 and y1, on four distinct indices."""
    n00, n01, n10, n11 = cells
    x0, x1 = n00 + n01, n10 + n11
    y0, y1 = n00 + n10, n01 + n11
    independent = x0 * x1 * y0 * y1
    single_collisions = n00 * x1 * y1 + n01 * x1 * y0 + n10 * x0 * y1 + n11 * x0 * y0
    double_collisions = n00 * n11 + n01 * n10
    return independent - single_collisions + double_collisions


def check_tables():
    tables = words = 0
    for size in range(4, 10):
        slots = list(permutations(range(size), 4))
        for n00 in range(size + 1):
            for n01 in range(size - n00 + 1):
                for n10 in range(size - n00 - n01 + 1):
                    cells = (n00, n01, n10, size - n00 - n01 - n10)
                    columns = [pair for pair, count in zip(product(range(2), repeat=2), cells)
                               for _ in range(count)]
                    x, y = zip(*columns)
                    total = sum(x[i] == 0 and y[j] == 0 and x[k] == 1 and y[l] == 1
                                for i, j, k, l in slots)
                    assert total == accepted_injections(cells)
                    unconditional = Fraction(x.count(0) * y.count(0) * x.count(1) * y.count(1),
                                             size ** 4)
                    collision_probability = 1 - Fraction(perm(size, 4), size ** 4)
                    assert abs(Fraction(total, len(slots)) - unconditional) <= collision_probability
                    tables += 1
                    words += len(slots)
    return tables, words


def star_price(a, b):
    # Integer binomial survival counts compute E[min] without a floating-point comparison.
    def tails(n):
        return [sum(comb(n, i) * 3 ** (n - i) for i in range(j, n + 1))
                for j in range(1, min(a, b) + 1)]
    numerator = sum(x * y for x, y in zip(tails(a), tails(b)))
    return Fraction(numerator, (a + b) * 4 ** (a + b))


if __name__ == "__main__":
    print("Contingency tables and labelled injections:", *check_tables())
    together, staggered = (Fraction(accepted_injections(c), 2 * perm(4, 4))
                           for c in ((2, 0, 0, 2), (1, 1, 1, 1)))
    assert (together, staggered) == (Fraction(1, 12), Fraction(1, 24))
    print("Same-marginal injective prices and independent price:", together, staggered, Fraction(1, 32))
    through_29 = max(star_price(a, n - a) for n in range(1, 30) for a in range(n + 1))
    at_30 = star_price(15, 15)
    assert through_29 < Fraction(3, 32) < at_30 - Fraction(74, 2 ** 25)
    print("Maximum through 29, and balanced price at 30:", through_29, at_30)
    print("Soundness margin after all 74 charges:", at_30 - Fraction(74, 2 ** 25) - Fraction(3, 32))
