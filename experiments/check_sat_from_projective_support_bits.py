"""Check literal shared-mask controls and adversarial bit replies on complete padded prints."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_integer_counts_from_cube_root_prime_scores import (
    reverse_padding, satisfied, verify_print, witness_score,
)
from sat_from_projective_support_bits import decide_core_from_support_bits, decide_from_support_bits
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def mask_cycle(names, hidden_word, number_of_words):
    """One shared mask follows the directed cycle; two final rows select its allowed values."""
    rows = []
    for i in range(names):
        left, right, third = (1 + (i + j) % names for j in range(3))
        rows.extend(((-left, right, third), (-left, right, -third)))
    a, b, c = 1, 3, 5
    endings = {
        2: ((a, -b, c), (-a, b, -c)),
        1: ((a, b, c), (-a, b, -c)),
        0: ((a, b, c), (-a, -b, -c)),
    }
    rows.extend(endings[number_of_words])
    return tuple(tuple(-v if hidden_word >> (abs(v) - 1) & 1 else v for v in row)
                 for row in rows)


def check_masks():
    assignments = 0
    for names, primes in ((5, (2, 3, 5)), (6, (2, 3))):
        mask = 21
        full_mask = (1 << names) - 1
        expected_sets = ([], [mask ^ full_mask], sorted([mask, mask ^ full_mask]))
        systems = [mask_cycle(names, mask, count) for count in range(3)]
        scopes = [tuple(tuple(map(abs, row)) for row in rows) for rows in systems]
        assert scopes[0] == scopes[1] == scopes[2]
        for count, rows in enumerate(systems):
            words = [w for w in range(1 << names) if satisfied(w, rows)]
            assert words == expected_sets[count]
            assert all(len(set(map(abs, row))) == 3 for row in rows)
            assert max(Counter(abs(v) for row in rows for v in row).values()) == 8
            for prime in primes:
                points = [(1, x) for x in range(prime)] + [(0, 1)]
                hits = sum(witness_score(words, weights, prime) != 0
                           for weights in product(points, repeat=names))
                expected = (0, prime ** names,
                            2 * prime ** names - prime * (prime - 1) ** (names - 1))
                assert hits == expected[count]
                assignments += len(points) ** names

    names, prime = 512, 257
    support = Fraction(2 * prime ** names - prime * (prime - 1) ** (names - 1),
                       (prime + 1) ** names)
    assert support < Fraction(1, 3)
    return assignments, float(support)


def check_literal_padding():
    rng = Random(4956)
    names, total = 5, 11
    comparisons = 0
    for count in range(3):
        core = mask_cycle(names, 21, count)
        printed = ternary_padded_formula(core, names, total, 2)
        heads = [w for w in range(1 << names) if satisfied(w, core)]
        words = [w for w in range(1 << total) if satisfied(w, printed)]
        assert len(words) == 6 * count
        for prime in (2, 3, 7):
            points = [(1, j) for j in range(prime)] + [(0, 1)]
            for _ in range(32):
                weights = rng.choices(points, k=total)
                factored = witness_score(heads, weights[:names], prime)
                factored *= reverse_padding(prime, weights[names:])
                assert witness_score(words, weights, prime) == factored % prime
                comparisons += 1
    return comparisons


def check_registered_prints():
    names = 5
    total = (names + 16) ** 3
    receipts = []
    for count in range(3):
        core = mask_cycle(names, 21, count)
        heads = [w for w in range(1 << names) if satisfied(w, core)]
        calls = errors = positives = 0
        first_print = None

        def noisy_bit(prime, printed, weights):
            nonlocal calls, errors, positives, first_print
            if first_print is None:
                verify_print(core, names, total, 2, printed)
                degrees = Counter(abs(v) for row in printed for v in row)
                assert len(degrees) == total and max(degrees.values()) == 8
                first_print = printed
            assert printed is first_print and len(weights) == total and prime == 673
            head = witness_score(heads, weights[:names], prime)
            truth = head * reverse_padding(prime, weights[names:]) % prime != 0
            # Deterministic activity-dependent error on exactly floor(K/3) first points.
            wrong = weights[0][0] == 1 and weights[0][1] < (prime + 1) // 3
            answer = truth != wrong
            calls += 1
            errors += wrong
            positives += answer
            return answer

        answer = decide_core_from_support_bits(core, names, 2, noisy_bit, Random(990 + count))
        assert answer == bool(count) and calls == 65 and 0 < errors < calls
        receipts.append((calls, errors, positives))

    # Exercise the normal entry on one free name. Its core score is a+b.
    def free_bit(prime, printed, weights):
        assert printed[-1][0] == 1 and len(weights) == 17 ** 3
        return sum(weights[0]) * reverse_padding(prime, weights[1:]) % prime != 0

    assert decide_from_support_bits((), 1, free_bit, Random(731))
    assert decide_from_support_bits((), 0, None, None)
    return total, receipts


if __name__ == "__main__":
    print("Literal mask evaluations and the 512-name support", check_masks())
    print("Full signed scores on the joined controls", check_literal_padding())
    print("Registered size and (calls, bit errors, positive votes)", check_registered_prints())
