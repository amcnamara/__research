"""Exact shared-site agreement operators for the supplied folded SAT Pauli table."""

from fractions import Fraction
from math import comb


def uniform_axis_mass(dimension, printer):
    """Weight of the uniform Pauli law in the occurrence law (the rest is scalar)."""
    if dimension < 2 or dimension & (dimension - 1):
        raise ValueError("expected a positive qubit width")
    directions = dimension**2
    if printer == "ordinary":
        return 1 - Fraction(2, 3 * directions)
    if printer == "bare":
        return Fraction(34 * directions - 20, 57 * directions)
    if printer == "decorated":
        return Fraction(46 * directions - 26, 75 * directions)
    raise ValueError("unknown printer")


def same_pair_success(dimension, uniform_mass):
    return 1 - uniform_mass * Fraction(dimension - 1, 2 * dimension)


def mixed_pair_success(dimension, uniform_mass):
    return 1 - uniform_mass * Fraction(dimension - 1, 3 * dimension)


def local_matrices(dimension, uniform_mass):
    """Same pair, and the two opposite pairs, in the two singlet embedding columns."""
    a = 1 - uniform_mass / 2
    overlap_term = uniform_mass / (2 * dimension)
    return (
        ((a, overlap_term), (overlap_term, a)),
        ((1, overlap_term), (0, a)),
        ((a, 0), (overlap_term, 1)),
    )


def count_transition(matrix, length, source, target):
    """Weight of target words of the given size from one word with source ones."""
    zeroes = length - source
    total = 0
    for from_ones in range(max(0, target - zeroes), min(source, target) + 1):
        from_zeroes = target - from_ones
        total += (
            comb(zeroes, from_zeroes) * comb(source, from_ones)
            * matrix[1][0]**from_zeroes * matrix[0][0]**(zeroes - from_zeroes)
            * matrix[1][1]**from_ones * matrix[0][1]**(source - from_ones)
        )
    return total


def repeated_agreement_matrix(dimension, uniform_mass, copies):
    """The exact optimum is the Perron root for a fixed globally transposed party."""
    if copies < 1:
        raise ValueError("expected at least one copy")
    matrices = local_matrices(dimension, uniform_mass)
    return [
        [sum(count_transition(m, copies, source, target) for m in matrices) / Fraction(3)
         for source in range(copies + 1)]
        for target in range(copies + 1)
    ]


def three_copy_quadratic(dimension, uniform_mass):
    """Trace and determinant of the two complementary weight classes."""
    m = repeated_agreement_matrix(dimension, uniform_mass, 3)
    a, b = m[0][0] + m[3][0], m[0][1] + m[3][1]
    c, d = m[1][0] + m[2][0], m[1][1] + m[2][1]
    return a + d, a * d - b * c


def three_copy_enclosure(dimension, uniform_mass, bits=40):
    """Dyadic enclosure of the optimum, using the characteristic polynomial."""
    trace, determinant = three_copy_quadratic(dimension, uniform_mass)
    low, high = trace / 2, Fraction(1)
    for _ in range(bits):
        middle = (low + high) / 2
        if middle * (middle - trace) + determinant <= 0:
            low = middle
        else:
            high = middle
    return low, high
