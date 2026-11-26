"""Exact slope, extremal-subspace and finite-grid checks over the binary field."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from homogeneous_grid_bias import apply, matrix, rank, spaces


def subspace_mask(basis):
    values = [0]
    for vector in basis:
        values.extend([v ^ vector for v in values])
    return sum(1 << v for v in values)


def records(a, matrices):
    return [(subspace_mask(u), len(u), rank(apply(A, x) for A in matrices for x in u))
            for u in spaces(a)]


def optimal(table, p, q):
    values = [p * i - q * j for _, i, j in table]
    best = max(values)
    return best, [row for row, value in zip(table, values) if value == best]


def exceptional(table, a, b):
    candidates = sorted({Fraction(p, q) for p in range(1, b+1) for q in range(1, a+1)})
    probes = sorted(set(candidates + [candidates[0]/2, candidates[-1]+1]
                        + [(low+high)/2 for low, high in zip(candidates, candidates[1:])]))
    previous = 0
    ratios = []
    for alpha in probes:
        p, q = alpha.as_integer_ratio()
        _, opts = optimal(table, p, q)
        _, low_data = optimal(table, (a+2)*p-1, (a+2)*q)
        _, high_data = optimal(table, (a+2)*p+1, (a+2)*q)
        low, = low_data
        high, = high_data
        assert previous & ~low[0] == 0
        previous = high[0]
        assert all(low[0] & ~m == 0 and m & ~high[0] == 0 for m, _, _ in opts)
        assert (len(opts) == 1) == (high == low)
        if high != low:
            assert alpha in candidates
            assert (high[1]-low[1]) % q == 0
            assert (high[2]-low[2]) % p == 0
            if high[1]-low[1] == q:
                assert len(opts) == 2
            ratios.append(alpha)
    assert sum(f.denominator for f in ratios) <= a
    assert sum(f.numerator for f in ratios) <= b
    assert len(ratios)**3 <= 32*a*b
    return ratios


def grid_scaled(table, a, p, q, t):
    best, opts = optimal(table, p, q)
    scaled = sum(Fraction(2)**(-t*(best-p*i+q*j))
                 * prod(1-Fraction(2)**(k-p*t) for k in range(i))
                 for _, i, j in table)
    return scaled, len(opts)


def exhaustive():
    families = 0
    blowups = 0
    for a, b in [(1, 2), (2, 1), (2, 2)]:
        all_matrices = list(product(range(1 << b), repeat=a))
        for matrices in combinations(all_matrices, 2):
            table = records(a, matrices)
            exceptional(table, a, b)
            for p, q in [(1, 1), (1, 2), (2, 1)]:
                guess, opts = optimal(table, p, q)
                expansion = [tuple((col << (j*b)) if src == i else 0
                                   for src in range(p) for col in A)
                             for A in matrices for i in range(p) for j in range(q)]
                wide_guess, wide_opts = optimal(records(p*a, expansion), 1, 1)
                assert wide_guess == guess
                assert len(wide_opts) == len(opts)
                scaled, count = grid_scaled(table, a, p, q, a*a+5)
                assert abs(scaled - count) <= Fraction(count, 16)
                blowups += 1
            families += 1
    return families, blowups


def block_instance(slopes, domain_pad, codomain_pad):
    a = sum(x.denominator for x in slopes) + domain_pad
    b = sum(x.numerator for x in slopes) + codomain_pad
    units = []
    a0 = b0 = 0
    for x in slopes:
        for i in range(a0, a0+x.denominator):
            for j in range(b0, b0+x.numerator):
                cols = [0]*a
                cols[i] = 1 << j
                units.append(tuple(cols))
        a0 += x.denominator
        b0 += x.numerator
    return a, b, units


def check_blocks():
    cases = 0
    slopes = [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3)]
    for length in range(4):
        for subset in combinations(slopes, length):
            for dp, cp in [(0, 0), (1, 2)]:
                a, b, units = block_instance(subset, dp, cp)
                if a and b:
                    assert exceptional(records(a, units), a, b) == list(subset)
                    cases += 1
    return cases


def check_imbalance():
    cases = 0
    for d in range(1, 5):
        identity = matrix(d, [(i, i) for i in range(d)])
        table = records(d, [identity])
        for v in range(1, 7):
            for g in range(d+1, d+5):
                u = v+g
                scaled, _ = grid_scaled(table, d, u, v, 1)
                e = Fraction(2)**(d-g)
                hyperplanes = (1-Fraction(2)**(d-u)
                               + ((1 << d)-1)*Fraction(2)**(-g)*(1-Fraction(2)**(d-1-u)))
                assert max(1, hyperplanes) <= scaled <= 1 + e/(1-e)
                cases += 1
    return cases


if __name__ == "__main__":
    families, blowups = exhaustive()
    print("matrix families and weighted blow-ups:", families, blowups)
    print("prescribed exceptional ratio sets with padding:", check_blocks())
    print("axis and hyperplane bounds:", check_imbalance())
