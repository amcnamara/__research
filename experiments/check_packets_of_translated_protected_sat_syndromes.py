"""Literal translated queries, two signed disclosures and limiting ranks."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_inner_product_in_one_marked_regular_prism_coordinate import cube, small_layout
from check_majority_on_uniform_reached_regular_syndromes import entropy_bounds
from decode_a_received_marked_regular_syndrome import representative
from packets_of_translated_protected_sat_syndromes import (
    Packets, extended_layout, rank_bits, unrank,
)


def ranks():
    checked = 0
    for n in range(12):
        for w in range(n+1):
            for r, group in enumerate(combinations(range(n), w)):
                if r >= 1 << rank_bits(n, w):
                    break
                assert tuple(n-x for x in unrank(n, w, r)) == group
                checked += 1
    # Compare distinct translated packets on a cyclic pad, including its two
    # dependent columns exactly when its length is divisible by three.
    for n in range(3, 16):
        syndromes, independent = set(), set()
        for word in range(1 << n):
            val = sum((sum((word >> ((i+j) % n)) & 1 for j in range(3)) % 2) << i
                      for i in range(n))
            syndromes.add(val)
            if word < 1 << (n-2):
                independent.add(val)
        assert len(independent) == 1 << (n-2)
        assert len(syndromes) == 1 << (n-2*(n % 3 == 0))
    print("lexicographic ranks, exhaustive pad bits", checked, n)


def optimize(k, h, r, n, left, right):
    def weights(v):
        return (v**3/(1+v**3), v**4/(1+v**4))

    lo, hi = F(0), F(1)
    for _ in range(56):
        mid = (lo+hi)/2
        a, b = weights(mid)
        if 3*k*a/4+h*b < r:
            lo = mid
        else:
            hi = mid
    a, b = weights(lo)
    low = (k*entropy_bounds(a)[0]+h*entropy_bounds(b)[0])/n
    a, b = weights(hi)
    high = (k*entropy_bounds(a)[1]+h*entropy_bounds(b)[1])/n
    assert left < low <= high < right
    print("extremal rates", float(a), float(b), float(low), float(high))


def rates():
    assert F(3, 4)*F(7, 800)*(129+F(1, 32)) < F(111, 128)
    assert F(7, 800)-F(1, 4096) >= F(85, 10000)
    assert (entropy_bounds(F(85, 10000))[0]-F(14, 4096))*F(16, 17) > F(63, 1000)
    assert 4*F(9, 32)*F(65535, 65536)**3 > F(112491, 100000)
    assert F(3, 4)*F(1985, 100000)+F(1, 8)*F(55, 10000)+F(1, 100000) < F(1249, 80000)
    lo = (entropy_bounds(F(198, 10000))[0]+F(1248, 10000)*entropy_bounds(F(549, 100000))[0])
    assert (lo-F(1, 10000))*F(8, 9) > F(13, 100)
    optimize(898, 53, F(27, 4), 952, F("0.076523285069"), F("0.076523285070"))
    optimize(1, F(1, 8), F(1, 64), F(9, 8), F("0.130775231331"), F("0.130775231332"))


def dense_pairs():
    # Free input labels contribute one consecutive pair each. Count independent
    # ternary tests using the distribution of their binary linear coefficients.
    from collections import Counter
    from majority_on_uniform_reached_regular_syndromes import Evaluation
    for q, modulus in [(4, 7), (16, 19), (64, 67), (256, 283)]:
        m = q.bit_length()-1
        field = Evaluation(q, modulus, 2*m)
        hist = Counter()
        for x in range(q):
            col = [field.powers[x][2*j] ^ field.powers[x][2*j+1] for j in range(m)]
            for h in range(q):
                hist[sum(((h & c).bit_count() & 1) << j for j, c in enumerate(col))] += 1
        rank3 = 0
        for x, f in hist.items():
            for y, g in hist.items():
                if x and y and x != y:
                    rank3 += f*g*(q*q-hist[0]-f-g-hist[x ^ y])
        assert rank3 >= q**6-7*max(hist.values())*q**4
        print("degree, maximum multiplicity, independent triples", m, max(hist.values()), rank3, q**6)


def as_array(word):
    return np.frombuffer(word, dtype=np.uint8)


def sign(u, v):
    return int(u @ v) & 1


def file_from(seed, rows):
    a = np.zeros(len(seed), dtype=np.uint8)
    for j in range(3):
        np.bitwise_xor.at(a, rows[:, j], seed)
    return a


def literal(m, dense_kernel, per_bit, spare, rng, target):
    rows = rows_of(m)
    null = as_array(m.lift(dense_kernel))
    assert int(null.sum()) > 2*m.t and null[m.marker] and not any(syndrome(rows, null))
    seeds = [rng.integers(2, size=m.size, dtype=np.uint8) for _ in range(3)]
    files = [file_from(seed, rows) for seed in seeds]
    print("physical size, t, marked distance", m.size, m.t, int(null.sum()))
    for expected in (0, 1):
        # Announcement uses only the declared public final rows.
        p = Packets(m, [62] if not expected else [61, 62], per_bit, spare)
        assert p.bits == target
        assert p.mask(0)[m.marker] == 0
        # Varied within-block ranks on the printed files. The count certifies
        # all ranks. Literal readout checks one legal rank string per sign.
        small = min(p.block_bits, 16)
        rank = sum(int(rng.integers(1 << small)) << (j*p.block_bits) for j in range(p.b))
        if p.spare_bits:
            rank += 17 << (p.b*p.block_bits)
        idle, active = map(as_array, p.pair(rank))
        shift = as_array(p.mask(rank))
        assert not np.array_equal(idle, active)
        assert np.array_equal(idle ^ active, as_array(p.announced))
        assert np.array_equal(as_array(syndrome(rows, shift)), idle)
        # Public computation of the seed character. Select a *long* linear
        # representative and also test its marked translate, before any lift.
        z = as_array(representative(m, p.announced))
        other = z ^ null
        assert np.array_equal(as_array(syndrome(rows, other)), as_array(p.announced))
        long = z if int(z.sum()) > m.t else other
        assert int(long.sum()) > m.t and long[m.marker] == 1-expected
        # Only the independent verifier now uses a true selection.
        real = as_array(m.lift(cube(2, expected+2)))
        trial = shift ^ real
        assert np.array_equal(as_array(syndrome(rows, trial)), active)
        assert trial[m.marker] == expected
        assert int(trial.sum()) <= p.real_bound <= m.t
        assert int(shift.sum()) == p.idle_weight
        miss = 0
        for seed, file in zip(seeds, files):
            for h in (0, 1):
                w = file.copy()
                w[m.marker] ^= h
                true_character = sign(as_array(p.announced), seed)
                history = sign(shift, w) ^ sign(trial, w)
                for test in (z, other):
                    # This is the measured diagonal conjugated by disclosure.
                    character = sign(test, w) ^ (h*int(test[m.marker]))
                    assert character == true_character
                    assert history ^ character == expected*h
                    miss += (history ^ sign(test, w)) != expected*h
        assert miss == len(seeds)
        print("bit, idle, active, budget, rank, uncorrected errors", expected,
              int(shift.sum()), int(trial.sum()), p.real_bound, p.bits, miss)


if __name__ == "__main__":
    ranks()
    rates()
    dense_pairs()
    random = np.random.default_rng(27712)
    layout, kernel = small_layout()
    literal(layout, kernel, F(985, 100000), F(213, 100000), random, 86049)
    wide = extended_layout(layout, 65536, F(9, 32))
    literal(wide, kernel, F(1985, 100000), F(55, 10000), random, 615113)
