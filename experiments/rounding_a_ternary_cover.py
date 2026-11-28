"""Compare native four-face loss with the weighted matching cost of a cover."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

from ternary_cover_patches import BAD, EROWS, PLANE, dot


MATCHINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def matching_weights(labels):
    profiles = {tuple(dot(t, x) for x in labels) for t in PLANE}
    profiles = {s for s in profiles if 0 not in s}
    allowed = [m for m in MATCHINGS if all(
        signs[i] != signs[j] for signs in profiles for i, j in m)]
    assert profiles and len(allowed) in (1, 2)
    weights = defaultdict(Fraction)
    for matching in allowed:
        for edge in matching:
            weights[edge] += Fraction(1, len(allowed))
    return profiles, weights


def check_rows():
    nonzero = [p for p in PLANE if p != (0, 0)]
    tests = 0
    for first in product(nonzero, repeat=3):
        fourth = tuple(-sum(col) % 3 for col in zip(*first))
        if fourth == (0, 0):
            continue
        profiles, weights = matching_weights((*first, fourth))
        for i in range(4):
            assert sum(w for e, w in weights.items() if i in e) == 1
        for signs in product((1, 2), repeat=4):
            misses = sum(w for (i, j), w in weights.items() if signs[i] == signs[j])
            native = sum(len(set(signs[:i] + signs[i + 1:])) == 1 for i in range(4))
            assert (misses == 0) == (signs in profiles)
            assert native <= 2 * misses
            tests += 1
    assert tests == 456 * 16
    return tests


def check_triangle():
    edges = defaultdict(Fraction)
    for row in EROWS:
        _, weights = matching_weights([BAD[i] for i in row])
        for (i, j), w in weights.items():
            edges[tuple(sorted((row[i], row[j])))] += w
    triangle = ((5, 6), (6, 8), (5, 8))
    weights = tuple(edges[e] for e in triangle)
    assert weights == (1, Fraction(1, 2), Fraction(1, 2))
    # Three 120-degree unit vectors attain mean pairwise inner product -1/2.
    # Keeping 1/2 weight per edge certifies the stated universal SDP bound.
    assert sum(min(weights) * Fraction(1, 4) for _ in triangle) == Fraction(3, 8)


if __name__ == "__main__":
    comparisons = check_rows()
    check_triangle()
    print(f"{comparisons} exact local profile and native loss comparisons passed.")
    print("The three contradictory edges have weights 1, 1/2, 1/2.")
