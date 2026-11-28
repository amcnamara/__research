"""Quadratic Gauss sums and entropy loss in fixed-energy binary baths."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, log, log2


def binary_rank(rows):
    basis = {}
    for v in rows:
        while v:
            pivot = v.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = v
                break
            v ^= basis[pivot]
    return len(basis)


def parity(x):
    return x.bit_count() % 2


def gauss_controls():
    total = 0
    observed = set()
    for dim in range(1, 7):
        points = range(1 << dim)
        pairs = list(combinations(range(dim), 2))
        all_bits = (1 << len(points)) - 1
        masks = range(1 << len(pairs)) if dim <= 5 else (
            0, 1, 17, 341, 2025, 4201, 7281, 12927, 22001,
            sum(1 << pairs.index(pair) for pair in [(0, 1), (2, 3), (4, 5)]))
        linears = [sum(parity(a & x) << x for x in points) for a in points]
        for mask in masks:
            polar = [0] * dim
            active_pairs = [pair for e, pair in enumerate(pairs) if mask >> e & 1]
            for i, j in active_pairs:
                polar[i] ^= 1 << j
                polar[j] ^= 1 << i
            rank = binary_rank(polar)
            assert rank % 2 == 0
            quad = sum((sum((x >> i & 1) * (x >> j & 1) for i, j in active_pairs) % 2) << x
                       for x in points)
            radical = [z for z in points if all(not parity(row & z) for row in polar)]
            for linear in linears:
                table = quad ^ linear
                expected_squared = (0 if any(table >> z & 1 for z in radical)
                                    else 1 << (2 * dim - rank))
                for truth_table in (table, all_bits ^ table):
                    ones = truth_table.bit_count()
                    assert (len(points) - 2 * ones)**2 == expected_squared
                    observed.add(Fraction(ones, len(points)))
                    total += 1
    expected = {Fraction(0), Fraction(1), Fraction(1, 2)}
    for half_rank in range(1, 4):
        for sign in (-1, 1):
            expected.add(Fraction(1, 2) + Fraction(sign, 2**(1 + half_rank)))
    assert observed == expected
    return total, len(observed)


def binary_entropy(p):
    return -sum(float(x) * log2(x) for x in (p, 1 - p) if x)


def relative_binary_entropy(p, ref):
    return sum(float(x) * log2(x / y) for x, y in ((p, ref), (1-p, 1-ref)) if x)


def entropy(counts):
    total = sum(counts.values())
    return log2(total) - sum(count * log2(count) for count in counts.values()) / total


def encoded(seed, groups, variable):
    bath = 0
    for g in range(groups):
        selector = (seed >> (3*g)) & 3
        switch = (seed >> (3*g+2)) & 1
        # Four quadratic indicators select exactly one port. The two linear
        # ports select another one unless its complement moves to the old word.
        local = (1 << selector) | (switch << 4)
        if g or not variable:
            local |= (1-switch) << 5
        bath |= local << (6*g)
    energy = (1-((seed >> 2) & 1)) if variable else 0
    # An old spin can be nonlinear without changing the bath degree promise.
    extra_old = int((seed & 7) == 7)
    return (energy, extra_old) if variable else (0, 0), bath


def shell_controls():
    checks = 0
    for groups in (1, 2, 3, 4):
        bonds, level = 6*groups, 2*groups
        target = Fraction(1, 3)
        distance = Fraction(1, 24)  # closest allowed nontrivial bias is 3/8
        for variable in (False, True):
            distribution = Counter(encoded(seed, groups, variable) for seed in range(1 << (3*groups)))
            assert all(old[0] + bath.bit_count() == level for old, bath in distribution)
            total = sum(distribution.values())
            probs = [Fraction(sum(c for (_, bath), c in distribution.items() if (bath >> i) & 1), total)
                     for i in range(bonds)]
            assert all(abs(q-target) >= distance for q in probs)
            kl = sum(relative_binary_entropy(q, target) for q in probs)
            assert kl + 1e-10 >= 2*bonds*float(distance)**2/log(2)
            avg_weight = sum(probs)
            predicted = (bonds*binary_entropy(target)
                         + float(avg_weight-bonds*target)*log2((1-target)/target) - kl)
            marginal_bound = sum(map(binary_entropy, probs))
            assert abs(predicted-marginal_bound) < 1e-10
            old_law = Counter()
            for (old, _), c in distribution.items():
                old_law[old] += c
            assert entropy(distribution) <= entropy(old_law) + marginal_bound + 1e-10
            if not variable:
                assert entropy(distribution) <= log2(comb(bonds, level)) + 1e-10
            # A mixture of rotations erases all individual bath-site bias
            # differences. Its entropy gain is bounded by its branch entropy.
            mixed = Counter()
            mask = (1 << bonds) - 1
            for (old, bath), count in distribution.items():
                for shift in range(bonds):
                    rotation = ((bath << shift) | (bath >> (bonds-shift))) & mask
                    mixed[old, rotation] += count
            assert entropy(mixed) <= entropy(distribution) + log2(bonds) + 1e-10
            assert all(sum(c for (_, y), c in mixed.items() if (y >> i) & 1)
                       == avg_weight * total for i in range(bonds))
            checks += len(distribution)
    return checks


if __name__ == '__main__':
    print("Quadratic truth tables checked, exact marginal values:", gauss_controls())
    print("Fixed/variable-shell encoding words, including rotated mixtures:", shell_controls())
