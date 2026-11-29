"""Literal signed bonds, projected free bits and original SAT degree constants."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from affine_heat_bath_on_received_signed_marks import AffineMarkBath, PENALTY, power_bounds
from check_weak_filter_on_the_original_marked_sat_lift import DEGREE, log_interval
from equality_sign_queries import rank
from readout_frontier import basis_insert


def exact_kernels():
    pairs = subsets = fibers = 0
    systems = (
        (3, (3, 6, 5, 3)),
        (4, (3, 6, 12, 9, 5)),
        (6, (15, 51, 60, 15, 51)),
    )
    for n, masks in systems:
        size = 1 << n
        for signs in (0, 1, (1 << len(masks)) - 2):
            for u in (F(2, 5), PENALTY):
                failures = [sum(((x & a).bit_count() % 2) ^ ((signs >> i) & 1)
                                for i, a in enumerate(masks)) for x in range(size)]
                G = [u**w for w in failures]
                kernel = [[F(0) for _ in range(size)] for _ in range(size)]
                joint = [F(0)] * (1 << len(masks))
                for x in range(size):
                    sat = [i for i, a in enumerate(masks)
                           if (a & x).bit_count() % 2 == (signs >> i) & 1]
                    for count in range(len(sat) + 1):
                        for indices in combinations(sat, count):
                            bond = sum(1 << i for i in indices)
                            prob = (1-u)**count * u**(len(sat)-count)
                            allowed = [y for y in range(size) if all(
                                not ((x ^ y) & masks[i]).bit_count() % 2 for i in indices)]
                            assert len(allowed) == size >> rank(masks[i] for i in indices)
                            joint[bond] += G[x] * prob
                            for y in allowed:
                                kernel[x][y] += prob / len(allowed)
                            fibers += 1
                for x in range(size):
                    assert sum(kernel[x]) == 1
                    for y in range(size):
                        assert G[x]*kernel[x][y] == G[y]*kernel[y][x]
                        pairs += 1
                for bond, value in enumerate(joint):
                    indices = [i for i in range(len(masks)) if bond >> i & 1]
                    words = sum(all((x & masks[i]).bit_count() % 2 == (signs >> i) & 1
                                    for i in indices) for x in range(size))
                    assert value == (1-u)**len(indices) * u**(len(masks)-len(indices)) * words
                    subsets += 1
    return pairs, subsets, fibers


def projected_free_bits():
    rng = Random(20261129)
    checks = 0
    for n in range(2, 6):
        for _ in range(12):
            k = min(7, (1 << n) - 1)
            masks = rng.sample(range(1, 1 << n), k)
            code = {sum(((v & x).bit_count() % 2) << j for j, v in enumerate(masks))
                    for x in range(1 << n)}
            for _ in range(12):
                fixed = rng.randrange(1 << k)
                current = rng.choice(sorted(code))
                pivots = {}
                for j, a in enumerate(masks):
                    if fixed >> j & 1:
                        basis_insert(pivots, a)
                frozen_rank = len(pivots)
                keep = fixed
                for j, a in enumerate(masks):
                    if not (fixed >> j & 1) and basis_insert(pivots, a):
                        keep |= 1 << j
                d = k-rank(masks)-fixed.bit_count()+frozen_rank
                assert k-keep.bit_count() == d
                allowed = [v for v in code if not (v ^ current) & fixed]
                lookup = {v & keep: v for v in allowed}
                assert len(lookup) == len(allowed) == 1 << (rank(masks)-frozen_rank)
                counts = Counter()
                costs = Counter()
                for free in range(1 << k):
                    if (free ^ current) & fixed:
                        continue
                    projected = lookup[free & keep]
                    counts[projected] += 1
                    costs[(free ^ projected).bit_count()] += 1
                    checks += 1
                assert set(counts.values()) == {1 << d}
                assert costs == {j: len(allowed)*comb(d, j) for j in range(d+1)}
    return checks


def actual_constants():
    u = PENALTY
    ln2 = log_interval(F(2))
    lnu = log_interval(u)
    assert 1-u < F(41, 10**6)
    assert DEGREE * lnu[0] > -210 * ln2[0]
    assert F(1, 10000)*ln2[0] - (1-u) > F(1, 200000)
    assert 2*F(295, 100000)**2 - F(60, DEGREE)*ln2[1] > F(1, 200000)
    tests = 0
    for value, count, bits in product((F(2, 7), F(11, 12), u), (0, 1, 2, 33, 121), (4, 17, 30)):
        low, high = power_bounds(value, count, bits)
        assert low <= (1 << bits)*value**count <= high
        assert high-low <= max(1, 3*count)
        tests += 1
    rng = Random(195)
    bath = AffineMarkBath(6, {15: (0, 1190440), 51: (2390, 2378490), 60: (1190440, 0)})
    word = rng.getrandbits(bath.n)
    trace = []
    for _ in range(96):
        draw = bath.step(word, rng)
        assert rank(draw.frozen) == draw.retained_rank == bath.rank - draw.fresh_rank
        assert all(not ((draw.word ^ word) & a).bit_count() % 2 for a in draw.frozen)
        trace.append((draw.retained_rank, bath.failures(draw.word)))
        word = draw.word
    return tests, len(trace), sorted(set(trace))


if __name__ == "__main__":
    print("Reversible word pairs, literal bond sums and conditioned fibers", exact_kernels(), flush=True)
    print("Free bit strings and exact rank-correction histograms", projected_free_bits(), flush=True)
    print("Outward powers, actual-scale sweeps and attained rank/loss pairs", actual_constants())
