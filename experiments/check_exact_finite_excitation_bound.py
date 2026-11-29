"""Compare exact Gibbs means on all short integer loss profiles with the scalar optimum."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod


def moments(levels, base):
    top = max(levels)
    weights = [base ** (top - cost) for cost in levels]
    return sum(weights), sum(weight * cost for weight, cost in zip(weights, levels))


def check_profiles():
    profiles = 0
    lower_thermal_gaps = 0
    for base, size, height in product(range(2, 8), range(2, 10), range(2, 7)):
        other = size - 1
        extremal = max(Fraction(other * j, base**j + other) for j in range(height + 1))
        unit = Fraction(other, base + other)
        assert (extremal == unit) == (size <= (base - 1) ** 2)
        best = Fraction(0)
        for rest in combinations_with_replacement(range(height + 1), other):
            profile = (0,) + rest
            z, marked = moments(profile, base)
            assert marked * extremal.denominator <= extremal.numerator * z
            best = max(best, Fraction(marked, z))
            profiles += 1
        assert best == extremal
        if size > (base - 1) ** 2:
            second = Fraction(2 * other, base**2 + other)
            assert second > unit
            lower_thermal_gaps += 1
    return profiles, lower_thermal_gaps


def check_product():
    lists = ((1, 2, 2, 4), (0, 0, 2), (3, 4, 6, 7, 7))
    atoms = 0
    for base in (2, 3, 7, 17, 2**256):
        summed = [moments(values, base) for values in lists]
        total_mass = 0
        total_mark = 0
        for selected in product(*lists):
            weight = prod(base ** (max(values) - cost) for values, cost in zip(lists, selected))
            total_mass += weight
            total_mark += sum(selected) * weight
            atoms += 1
        assert total_mass == prod(z for z, _ in summed)
        assert Fraction(total_mark, total_mass) == sum(Fraction(mark, z) for z, mark in summed)
    return atoms


if __name__ == "__main__":
    profiles, failures = check_profiles()
    print(f"{profiles} integer loss profiles; {failures} parameter triples where level two beats level one")
    print(f"{check_product()} complete product atoms, including repeated minima and the registered activity")
