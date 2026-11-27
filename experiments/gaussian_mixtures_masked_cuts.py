"""Finite controls for Gaussian mixtures on masked path flags. Standard library only."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import pi, sqrt


def check_path_tuples():
    """Use the actual length-four fixed-parity shares and independent entering pads."""
    tubes = {}
    for parity in (0, 1):
        tubes[parity] = [
            (pad, shares[0], pad ^ shares[0])
            for shares in product(range(2), repeat=4)
            if sum(shares) % 2 == parity
            for pad in (0, 1)
        ]
    for left_parity, right_parity in product(range(2), repeat=2):
        counts = Counter(product(tubes[left_parity], tubes[right_parity]))
        assert len(counts) == 16 and set(counts.values()) == {16}


def check_linear_mixture(clauses):
    """Enumerate the seed and two independent Gaussian-coordinate signs."""
    components = 1 << clauses.bit_length()
    assert clauses + 1 <= components <= 2 * clauses
    for i, j in combinations(range(1, clauses + 1), 2):
        counts = Counter()
        for seed in range(components):
            a = (i & seed).bit_count() % 2
            b = (j & seed).bit_count() % 2
            for mark, left, right in product(range(2), repeat=3):
                counts[(a, mark ^ left), (b, mark ^ right)] += 1
        assert len(counts) == 16 and set(counts.values()) == {components // 2}
    return components


def check_contrasts():
    """Check identities per cut and projected second moments for both endpoints."""
    states = list(product(range(2), repeat=4))
    one_hot = [x for x in states if sum(x) == 1]
    projection = [[Fraction(int(a == b)) - Fraction(1, 4) for b in range(4)]
                  for a in range(4)]
    contrasts = {x: [bit - Fraction(sum(x), 4) for bit in x] for x in states}
    for x in states:
        distances = sum(x[a] ^ x[b] for a, b in combinations(range(4), 2))
        assert (sum(x) - 1) ** 2 == 1 + 2 * sum(x) - distances
        assert sum(value * value for value in contrasts[x]) <= 1
    for x, y in product(states, repeat=2):
        distance_form = sum(projection[a][b] * (x[a] ^ y[b])
                            for a, b in product(range(4), repeat=2))
        assert -distance_form / 2 == sum(a*b for a, b in zip(contrasts[x], contrasts[y]))
    for family, count_defect in [(one_hot, 0), (states, 2)]:
        assert sum((sum(x) - 1) ** 2 for x in family) == count_defect * len(family)
        for a, b in product(range(4), repeat=2):
            assert sum(contrasts[x][a] for x in family) == 0
            second = sum(contrasts[x][a] * contrasts[x][b] for x in family) / len(family)
            assert second == projection[a][b] / 4


def check_margins():
    defect = 1e-4
    contrast = 1 / 200
    Gaussian_margin = 1 / (pi * (1 + 2 * sqrt(2)) ** 2)
    assert 2 * (contrast + sqrt(defect) / 4) + 2 * defect < Gaussian_margin
    assert (2 + 14) * 1e-6 < defect / 2
    rho_squared = Fraction(1, 80000)
    assert Fraction(3, 4 * 10**6) + Fraction(3, 10**6) < 9 * rho_squared / 16
    return Gaussian_margin


if __name__ == "__main__":
    check_path_tuples()
    check_contrasts()
    for clauses in (2, 3, 4, 7, 15, 31):
        components = check_linear_mixture(clauses)
        print(f"{clauses} clauses: all flag pairs uniform with {components} components")
    print(f"Five-site exclusion margin {check_margins():.8f}; exact moment controls passed")
