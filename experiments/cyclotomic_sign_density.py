"""Finite algebra behind the cyclotomic sign test. No numerical L-values are used."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod


def gf2_rank(words):
    pivots = {}
    for word in words:
        while word:
            bit = word.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = word
                break
            word ^= pivots[bit]
    return len(pivots)


def check_densities(n):
    """Compute the sign histogram for each truth table over all binary matrices H."""
    choices = list(product((0, 1), repeat=n))
    tuples = list(product(range(1 << n), repeat=n))
    independent = {cols for cols in tuples if gf2_rank(cols) == n}
    masks = Counter()
    for cols in product(range(1 << n), repeat=2*n):
        surviving = 0
        for index, bits in enumerate(choices):
            selected = tuple(cols[2*i + b] for i, b in enumerate(bits))
            if selected in independent:
                surviving |= 1 << index
        masks[surviving] += 1
    matrices = sum(masks.values())
    densities = []
    for table in range(1 << len(choices)):
        negative = sum(frequency for mask, frequency in masks.items()
                       if (mask & table).bit_count() % 2)
        if table == 0:
            assert negative == 0
        else:
            density = Fraction(negative, matrices)
            densities.append(density)
            assert Fraction(9, 32) <= density <= Fraction(1, 2)
    single = Fraction(prod((1 << n) - (1 << i) for i in range(n)), 1 << (n*n))
    assert min(densities) == single
    return matrices, len(densities) + 1, min(densities), max(densities)


def check_galois_orbits():
    """Count actual subgroup orbits of roots in Q(zeta_105), independently of rank."""
    primes = (3, 5, 7)
    modulus = prod(primes)
    units = [u for u in range(modulus) if gcd(u, modulus) == 1]
    squares = [{a*a % p for a in range(1, p)} for p in primes]
    legendre = {u: sum((u % p not in sq) << i for i, (p, sq) in
                       enumerate(zip(primes, squares))) for u in units}
    tests = 0
    for cols in product(range(4), repeat=3):
        kernel = []
        for mask in range(8):
            val = 0
            for i, col in enumerate(cols):
                if mask >> i & 1:
                    val ^= col
            if val == 0:
                kernel.append(mask)
        subgroup = [u for u in units if all((legendre[u] & c).bit_count() % 2 == 0
                                             for c in kernel)]
        for support in range(8):
            indices = [i for i in range(3) if support >> i & 1]
            order = prod(primes[i] for i in indices)
            roots = {j for j in range(modulus) if modulus // gcd(j, modulus) == order}
            orbits = 0
            while roots:
                j = next(iter(roots))
                roots.difference_update(j*u % modulus for u in subgroup)
                orbits += 1
            expected = 1 << (len(indices) - gf2_rank(cols[i] for i in indices))
            assert orbits == expected
            tests += 1
    return tests


def check_equality_contractions(m):
    """Build the full contraction map of the equality form in a coordinate basis."""
    terms = [0]
    for block in range(m):
        # Local covectors are ordered e0, e1, f0, f1.
        terms = [term | (pair << (4 * block)) for term in terms for pair in (5, 10)]

    output_indices = {}
    columns = {}
    for term in terms:
        contracted = term
        while True:
            remainder = term ^ contracted
            index = output_indices.setdefault(remainder, len(output_indices))
            columns[contracted] = columns.get(contracted, 0) ^ (1 << index)
            if contracted == 0:
                break
            contracted = (contracted - 1) & term

    rank = gf2_rank(columns.values())
    assert rank == 6**m
    return rank


if __name__ == "__main__":
    print("Galois subgroup and order-stratum comparisons:", check_galois_orbits())
    for n in range(1, 4):
        matrices, tables, low, high = check_densities(n)
        print(f"n={n}, {matrices} matrices, {tables} truth tables, positive range {low} to {high}")
    for m in range(1, 5):
        print(f"{m} equalities, full contraction rank {check_equality_contractions(m)}")
