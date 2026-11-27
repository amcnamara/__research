"""Check the rational Hellinger reduction by constructing its complete tagged laws."""

from fractions import Fraction
from itertools import product
from math import pi, sqrt


def complement(first, second):
    return sum(2 * p * q / (p + q) for p, q in zip(first, second) if p + q)


def weighted_harmonic(first, second, t):
    return sum(p * q / (t*t*p + q) for p, q in zip(first, second) if p*q)


def padded_pair(first, second, t):
    keep = t*t / (1 + t*t)
    return ([keep * p for p in first] + [1-keep, Fraction(0)],
            [(1-keep) * q for q in second] + [Fraction(0), keep])


def build(first, second, grid):
    h = Fraction(1, grid)
    branches = []
    midpoint_sum = Fraction(0)
    for i in range(grid):
        t = (i + Fraction(1, 2)) * h
        weight = h * (1+t*t) / (2*t*t)
        for p, q in ((first, second), (second, first)):
            u, v = padded_pair(p, q, t)
            actual = complement(u, v)
            assert actual == 2*t*t/(1+t*t) * weighted_harmonic(p, q, t)
            branches.append((weight, u, v))
            midpoint_sum += h * weighted_harmonic(p, q, t)
    weight_sum = sum(weight for weight, _, _ in branches)
    normalizer = 1
    while normalizer < weight_sum:
        normalizer *= 2
    left, right = [], []
    for weight, u, v in branches:
        left.extend(weight / normalizer * x for x in u)
        right.extend(weight / normalizer * x for x in v)
    remaining = 1 - weight_sum / normalizer
    left.extend((remaining, 0))
    right.extend((0, remaining))
    assert sum(left) == sum(right) == 1
    actual = complement(left, right)
    assert normalizer * actual == midpoint_sum
    assert normalizer < 2 * (1 + 6 * grid)
    return midpoint_sum, normalizer, 1-actual


def main():
    tiny = Fraction(1, 1 << 190)
    laws = [[Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(1, 2), Fraction(1, 2), Fraction(0)],
            [Fraction(1, 9), Fraction(4, 9), Fraction(4, 9)],
            [tiny, 1-2*tiny, tiny]]
    tagged = branches = comparisons = 0
    largest_error = 0.0
    for p, q in product(laws, repeat=2):
        affinity = sum(sqrt(float(x*y)) for x, y in zip(p, q))
        for grid in (4, 8, 16):
            midpoint, _, _ = build(p, q, grid)
            error = abs(float(midpoint) - (pi/2)*affinity)
            assert error <= 2/grid
            largest_error = max(error, largest_error)
            tagged += 1
            branches += 2 * grid
        # Test both nondegenerate and boundary threshold promises numerically.
        # A small width grid suffices here when the sharper sampled margin holds.
        midpoint, normalizer, td = build(p, q, 16)
        for lo, hi in ((0, .25), (.25, .75), (.75, 1), (0, 1)):
            h2 = 1-affinity
            if lo < h2 < hi:
                continue
            m = 1 - pi*(1-(lo+hi)/2) / (2*normalizer)
            centered = (float(td) + 1-m) / 2
            assert ((centered > .5) == (h2 >= hi))
            assert abs(centered-.5) + 1e-12 >= (pi*(hi-lo)/4 - 2/16)/(2*normalizer)
            comparisons += 1
    print(f"{tagged} complete tagged comparisons, {branches} rational padding identities, "
          f"{comparisons} centered threshold cases; largest quadrature error {largest_error:.6g}")


if __name__ == "__main__":
    main()
