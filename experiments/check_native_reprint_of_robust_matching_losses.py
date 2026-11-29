"""Native weights, linear-image normalizers and the sharper verifier at the actual cold penalty."""

from collections import Counter
from fractions import Fraction
from math import comb, prod

from check_parity_scores_at_five_row_junctions import realize_source_word
from equality_sign_queries import rank
from native_reprint_of_robust_matching_losses import (
    excess, native_parity_weights, raw_nullity, reprinted_clauses, sharp_verifier)
from parity_scores_at_five_row_junctions import COLD, thermal_table
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_pair_summaries_on_affine_sat import clauses_for


def truth_type(row, word):
    return sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)


def source_factors():
    cases = 0
    for decorated in (False, True):
        table = thermal_table(decorated)
        good, bad = native_parity_weights(decorated)
        assert 8*COLD < bad/good < 16*COLD
        for charge in range(2):
            clauses = clauses_for(((1, 2, 3),), charge)
            for word in range(8):
                failed = (word.bit_count() % 2) != charge
                hist = sorted(truth_type(row, word) for row in clauses)
                assert hist == ([0, 2, 2, 2] if failed else [1, 1, 1, 3])
                assert prod(table[k] for k in hist) == (bad if failed else good)
                realize_source_word(clauses, word, decorated)
                cases += 1
    # Rational entropy budget at all positive sizes, absorbing both types of groups.
    assert 14*9980*8 < 3*(1 << 20)
    assert Fraction(242*3, 16) - 40 - Fraction(3, 8) == 5
    return cases


def syndrome_control():
    scopes = [(1, 3, 5), (2, 4, 5), (2, 3, 6), (1, 4, 6),
              (1, 7, 9), (2, 8, 9), (2, 7, 10), (1, 8, 10)]
    rows = [sum(1 << (i-1) for i in sites) for sites in scopes]
    nullity = 10-rank(rows)
    checks = sums = 0
    for charges in (0b00010000, 0b10110001, 0b01101001):
        clauses = clauses_for(scopes, charges)
        counts = Counter()
        mass = [Counter(), Counter()]
        for word in range(1 << 10):
            errors = sum((((word & mask).bit_count() ^ (charges >> j)) & 1) << j
                         for j, mask in enumerate(rows))
            counts[errors] += 1
            hist = Counter(truth_type(row, word) for row in clauses)
            assert hist[0] == errors.bit_count()
            assert hist[3] == len(rows)-hist[0] and hist[1] == 3*hist[3] and hist[2] == 3*hist[0]
            mass[word & 1][tuple(sorted(hist.items()))] += 1
            checks += 1
        assert set(counts.values()) == {1 << nullity}
        for decorated in (False, True):
            good, bad = native_parity_weights(decorated)
            table = thermal_table(decorated)
            scalar = good**len(rows)*(1 << nullity)
            absolute = sum(n*prod(table[k]**v for k, v in h)
                           for side in mass for h, n in side.items())
            predicted = scalar*sum((bad/good)**e.bit_count() for e in counts)
            assert absolute == predicted
            sums += 1
    return checks, sums


def real_reprints():
    data = []
    old_cases = (
        [(1, 2, 3)],
        [tuple(v * (-1 if p & (1 << i) else 1) for i, v in enumerate((1, 2, 3)))
         for p in range(8)],
    )
    for old in old_cases:
        lift = RobustMatchingLift(old, 13)
        n = len(old)
        count = 4*len(lift.base)
        baseline = 4*len(lift.gates)
        words = [lift.encode({j: (i >> (j-1)) & 1 for j in (1, 2, 3)}) for i in range(8)]
        losses = []
        for i, word in enumerate(words):
            old_loss = lift.old_loss(lift.round_wires(word))
            losses.append(old_loss)
            assert excess(lift, word) == 2*old_loss
            assert sharp_verifier(lift, word) == (32*old_loss < 3*n)
        assert 32*(baseline+2*losses[0]) < 3*4*count
        # Evaluate every individual source OR of the actual reprint at its public word.
        hist = Counter(truth_type(c, words[0]) for c in reprinted_clauses(lift))
        assert sum(hist.values()) == 4*count and hist[0] == baseline+2*losses[0]
        assert hist[1] == 3*hist[3] and hist[2] == 3*hist[0]
        # Each packet uses the same fixed anchor and fresh private names. Direct literal
        # native scoring within each truth-count class prices the complete printed word.
        native = 0
        for decorated in (False, True):
            for k, v in hist.items():
                local = (1 << k)-1
                native += v*realize_source_word([(1, 2, 3)], local, decorated)
        kernel = raw_nullity(lift)
        assert kernel > 0
        data.append((n, count, 4*count, kernel, min(losses), hist[0], native))
    return data


def fair_controls():
    tests = 0
    for m in (3, 17, 32, 128, 768):
        gates = 5*m
        groups = 6*gates
        allowed = (3*m)//32 + m//32
        numerator = sum(comb(groups, j)*7**j for j in range(allowed+1))
        assert (numerator << (59*m)) < 8**groups
        assert 48*(m//32) < 2*m-Fraction(3*m, 16)
        tests += 1
    return tests


if __name__ == "__main__":
    print("Complete literal factors on both printers:", source_factors(), flush=True)
    print("Raw syndromes and exact absolute native comparisons:", syndrome_control(), flush=True)
    print("Old clauses, parity rows, source OR rows, nullity, old optimum, public OR loss, native rows:",
          real_reprints(), flush=True)
    print("Finite fair-repair tails:", fair_controls())
