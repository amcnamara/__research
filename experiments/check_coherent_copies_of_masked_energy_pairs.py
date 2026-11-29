"""Explicit density matrices, balanced sign moments and actual masked packet states."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, isqrt, prod, sqrt
from random import Random

import numpy as np

from check_coded_inputs_for_the_physical_gap import proper_loss
from coherent_copies_of_masked_energy_pairs import (
    balanced_distance_interval, balanced_eigenvalues, completion_rows, conditioned_record,
    distance_interval, sector_totals,
)
from odd_walk_certificates_for_two_masked_gibbs_queries import PhysicalParityWalk


def record_stats(record):
    odd = set()
    active = 0
    for pair in record:
        if pair is not None:
            active += 1
            for v in pair:
                odd.symmetric_difference_update((v,))
    return tuple(sorted(odd)), active


def integer_sector_checks():
    rng = Random(703125)
    records = draws = 0
    for names, copies in ((1, 3), (2, 4), (3, 3), (4, 3)):
        rows = list(completion_rows(names, copies))
        totals = sector_totals(names, copies)
        counted = Counter()
        base = (None,) + tuple(product(range(names), repeat=2))
        for rec in product(base, repeat=copies):
            subset, active = record_stats(rec)
            counted[subset, active % 2] += names ** (2 * (copies - active))
            records += 1
        assert sum(counted.values()) == (2 * names**2) ** copies
        for (subset, p), value in counted.items():
            assert rows[-1][len(subset)][p] == value
            assert totals[len(subset)][p] == comb(names, len(subset)) * value
            for _ in range(16):
                rec = conditioned_record(names, rows, subset, p, rng)
                out, used = record_stats(rec)
                assert out == subset and used % 2 == p
                draws += 1
    # Huge named universe, three slots, with no name table constructed.
    names = (1 << 140) + 19
    rows = list(completion_rows(names, 3))
    for p in (0, 1):
        for _ in range(32):
            out, active = record_stats(conditioned_record(names, rows, (5, names - 3), p, rng))
            assert out == (5, names - 3) and active % 2 == p
            draws += 1
    return records, draws


def raw_density(names, copies, balanced):
    fields = [f for f in range(1 << names) if not balanced or f.bit_count() * 2 == names]
    columns = []
    for answer in (0, 1):
        vectors = []
        for field in fields:
            one = np.zeros((names, names, 2))
            for i, j in product(range(names), repeat=2):
                one[i, j, answer ^ (((field >> i) ^ (field >> j)) & 1)] = 1 / names
            state = np.ones(1)
            for _ in range(copies):
                state = np.kron(state, one.ravel())
            vectors.append(state)
        columns.append(np.array(vectors).T)
    plus, minus = columns
    delta = (plus @ plus.T - minus @ minus.T) / len(fields)
    eigen = np.linalg.eigvalsh(delta)
    assert abs(eigen.sum()) < 1e-10
    return abs(eigen).sum() / 2


def density_checks():
    cases = []
    for n, m in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (6, 1)):
        observed = raw_density(n, m, False)
        lo, hi = distance_interval(n, m, 48)
        assert hi - lo <= F(1, 1 << 48)
        assert float(lo) - 1e-10 <= observed <= float(hi) + 1e-10
        cases.append((n, m, round(float(observed), 10)))
        if n % 2 == 0:
            balanced = raw_density(n, m, True)
            bl, bh = balanced_distance_interval(n, m, 48)
            assert float(bl) - 1e-10 <= balanced <= float(bh) + 1e-10
            assert balanced + 1e-10 >= observed
            if m == 1:
                assert abs(balanced - 1 / sqrt(n - 1)) < 1e-10
    return cases


def balanced_spectra():
    entries = 0
    for n in (2, 4, 6, 8, 10):
        fields = [f for f in range(1 << n) if 2 * f.bit_count() == n]
        correlations = np.array([[(1 - 2 * (f ^ g).bit_count() / n)**2
                                  for g in fields] for f in fields])
        for m in range(5):
            same = ((1 + correlations) / 2)**m
            opposite = ((1 - correlations) / 2)**m
            even = (same + opposite) / (2 * len(fields))
            odd = (same - opposite) / (2 * len(fields))
            model = balanced_eigenvalues(n, m)
            assert all(a >= 0 and b >= 0 for _, a, b in model)
            assert sum(w * (a + b) for w, a, b in model) == 1
            for matrix, mode in ((even, 0), (odd, 1), (even @ odd, 2)):
                zeros = len(fields) - sum(w for w, _, _ in model)
                expected = [0.] * zeros
                for w, a, b in model:
                    expected.extend([float((a, b, a * b)[mode])] * w)
                measured = np.linalg.eigvalsh((matrix + matrix.T) / 2)
                assert np.max(np.abs(np.sort(expected) - measured)) < 1e-11
                entries += len(measured)
    return entries


def balanced_moments():
    rng = Random(7301)
    tests = mixed = 0
    for n in (4, 6, 8, 10):
        balanced = [f for f in range(1 << n) if f.bit_count() * 2 == n]
        # Signed products of differences live in the top incidence kernel.
        choices = []
        for h in range(min(4, n // 2) + 1):
            for _ in range(7):
                selected = rng.sample(range(n), 2 * h)
                pairs = list(zip(selected[::2], selected[1::2]))
                terms = {sum(1 << pair[choice] for pair, choice in zip(pairs, idx)):
                         (-1)**sum(idx) for idx in product(range(2), repeat=h)}
                values = [sum(c * (-1)**((s & f).bit_count()) for s, c in terms.items())
                          for f in balanced]
                choices.append((h, terms, values))
        for (h, left, a), (j, right, b) in product(choices, repeat=2):
            empirical = F(sum(x * y for x, y in zip(a, b)), len(balanced))
            scalar = prod((F(n - 2*i, n - 2*i - 1) for i in range(h)), start=F(1))
            same = sum(v * right.get(s, 0) for s, v in left.items())
            assert empirical == (scalar * same if h == j else 0)
            tests += 1
            mixed += h != j
    return tests, mixed


def literal_queries():
    rows_read = states = matched = loops = 0
    for decorated in (False, True):
        walk = PhysicalParityWalk(2, 2, decorated)
        printing = walk.printing
        words = list(product(range(2), range(2), range(4)))
        true = {}
        for q in words:
            choice = printing.seed_from_rows(0, 4, lambda i: printing.row(q, i))
            assert choice == q
            original = printing.printer.source(choice[:2])
            loss = min(proper_loss(original, w) for w in range(32))
            true[q] = int(loss == 0)
            rows_read += len(printing.readouts) + printing.switch_count
        assert sum(true.values()) * 2 == len(words)
        for x in (0, 1, 4, 5):
            hist = Counter()
            answer = 1 ^ (x.bit_count() % 2)
            for q, noise, tag in product(words, product(range(2), repeat=2), range(4)):
                left, right, pad = walk.step(x, 4, q, noise, tag)
                assert true[left] ^ true[right] ^ pad == answer
                hist[left, right, pad] += 1
                states += 1
            assert len(hist) == len(words)**2 and set(hist.values()) == {1}
            matched += sum(hist[q, r, true[q] ^ true[r] ^ answer]
                           for q, r in product(words, repeat=2))
            assert all(hist[q, q, answer] == 1 and hist[q, q, 1 ^ answer] == 0 for q in words)
            loops += len(words)
            # The known diagonal reference and every target have exactly the same two marginals.
            assert all(sum(hist[q, r, p] for r, p in product(words, (0, 1))) == len(words)
                       for q in words)
    return rows_read, states, matched, loops


def limit_controls():
    theoretical = sqrt(1 - exp(-1 / 8))
    values = []
    for names in (256, 4096, 65536, 1048576):
        m = isqrt(names) // 4
        lo, hi = distance_interval(names, m, 48)
        assert hi - lo <= F(1, 1 << 48)
        values.append((names, m, float(lo), float(hi)))
    assert abs(values[-1][2] - theoretical) < 3e-5
    assert distance_interval(40, 0) == (0, 0)
    balanced = balanced_distance_interval(65536, 64, 48)
    assert balanced[1] - balanced[0] <= F(1, 1 << 48)
    assert values[2][2] <= float(balanced[0]) < theoretical
    return values, tuple(float(x) for x in balanced), theoretical


if __name__ == "__main__":
    print("Explicit records and conditioned rank draws:", integer_sector_checks())
    print("Full Hilbert-space trace distances:", density_checks())
    print("Explicit balanced-field Gram eigenvalues checked:", balanced_spectra())
    print("Exact balanced moments and cross-layer zeroes:", balanced_moments())
    print("Physical marker reads, all target atoms, matched reference contributions and diagonal atoms:",
          literal_queries())
    print("Certified birthday-scale distances and the limit:", limit_controls())
