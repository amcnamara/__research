"""Literal native probabilities of perfect matchings and a finite-penalty competitor."""

from collections import Counter
from fractions import Fraction as F
from math import prod
from random import Random

from affine_product_side_search import solve_rows
from check_boolean_gates_in_four_lift_matchings import corrected_rank, literal_system
from flat_literal_corners_on_matching_gates import FlatMatchingCircuitLift, flat_guarded_cnf
from parity_scores_at_five_row_junctions import COLD, thermal_table


def floor_log2(value):
    guess = value.numerator.bit_length() - value.denominator.bit_length()
    return guess - (value < F(2)**guess)


def hit_profile(rows, word):
    counts = [0]*4
    errors = []
    for i, row in enumerate(rows):
        truth = sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)
        counts[truth] += 1
        if not truth % 2:
            errors.append(i)
    return tuple(counts), tuple(errors)


def intersections(rows, errors):
    occurrences = Counter(abs(v) for i in errors for v in rows[i])
    # This linear scope printer has at most one shared site per distinct pair.
    return sum(d*(d-1)//2 for d in occurrences.values())


def profile_ratio(numerator, denominator, hs):
    return prod(h**(a-b) for a, b, h in zip(numerator, denominator, hs))


def fixed_strength_bounds():
    """Certified bits in the worst word, the mediated parity, and the reference."""
    results = []
    for decorated in (False, True):
        h0, h1, h2, h3 = thermal_table(decorated, COLD)
        assert h0 < h1 < h2 < h3
        raw_ratio = h3**1348 / (h0**4 * h1**1332 * h2**12)
        parity = h0*h2**3 / (h1**3*h3)
        reference = h0*h1 / (h2*h3)
        floors = tuple(map(floor_log2, (raw_ratio, parity, reference)))
        assert floors == ((4409, -253, -258), (4814, -253, -259))[decorated]
        results.append(floors)
    return results


def soft_competitors():
    results = Counter()
    rng = Random(97174)
    for padding in (2, 3, 4):
        original, sentinel, valuation = flat_guarded_cnf([()], 0, padding)
        flag = padding+1
        gates = list(original.gates)
        gate = gates.index((flag, flag, 0, 0))
        gates[gate] = (flag, flag, 0, 1)
        alternate = FlatMatchingCircuitLift(gates)
        rows = tuple(original.signed_rows())
        alt_rows = tuple(alternate.signed_rows())
        system = literal_system(rows)
        alt_system = literal_system(alt_rows)
        assert [a for a, b in system] == [a for a, b in alt_system]
        switched = {i for i, ((_, b), (_, c)) in enumerate(zip(system, alt_system)) if b != c}
        assert switched == {4*(original.first_group[gate]+4*clone)+j for clone in range(4) for j in range(4)}
        baseline = valuation(0)
        baseline_support = original.matching(baseline)
        baseline_raw = original.raw_witness(baseline)
        good_profile, checked = hit_profile(rows, baseline_raw)
        assert checked == baseline_support and sentinel not in checked and not intersections(rows, checked)
        rank = corrected_rank(system, checked)
        expected_nullity = 3*len(gates)+len(original.occurrences)+1
        assert rank is not None and 2*original.fibers-rank == expected_nullity
        _, basis = solve_rows(((a, 0) for a, _ in system), 2*original.fibers)
        directions = tuple(x for x in basis if x)
        assert len(directions) == expected_nullity
        assert sum(original.values_ok(valuation(i)) for i in range(2 << padding)) == 1
        assert sum(alternate.values_ok(valuation(i)) for i in range(2 << padding)) == 1 << padding
        # A fixed discrepancy list determines a coset of the same raw kernel.
        # The alternate source changes right sides only. Check both nonempty
        # fibers directly and verify a raw word for every other contender.
        bad_supports = set()
        for pad in range(1 << padding):
            values = valuation((1 << padding) | pad)
            assert alternate.values_ok(values) and not original.values_ok(values)
            target = alternate.matching(values)
            assert alternate.extract(target) == values
            expected = tuple(sorted(switched.symmetric_difference(target)))
            assert expected not in bad_supports and sentinel in expected
            bad_supports.add(expected)
            if pad == 0:
                assert corrected_rank(system, expected) == corrected_rank(alt_system, target) == rank
            for common in (0, 1):
                candidate = alternate.raw_witness(values, common)
                assert hit_profile(alt_rows, candidate)[1] == target
                counts, actual = hit_profile(rows, candidate)
                assert actual == expected and intersections(rows, actual) == 12
                assert len(actual) == len(checked)+8
                assert tuple(a-b for a,b in zip(counts, good_profile)) == (2, -6, 6, -2)
                for decorated in (False, True):
                    hs = thermal_table(decorated, COLD)
                    even = hs[0]*hs[2]**3
                    odd = hs[1]**3*hs[3]
                    assert profile_ratio(counts, good_profile, hs) == (even/odd)**2
                    assert floor_log2((even/odd)**2) == (-506 if decorated else -505)
                    results['native_ratios'] += 1
                results['rescored_raw_words'] += 1
            # The coefficient matrix is shared. One independently uniform kernel
            # word probes the same noncanonical high-bit variation on both sides.
            change = 0
            for direction in directions:
                if rng.randrange(2):
                    change ^= direction
            assert hit_profile(rows, baseline_raw ^ change) == (good_profile, checked)
            assert hit_profile(rows, candidate ^ change) == (counts, expected)
            results['noncanonical_fiber_pairs'] += 1
        assert len(bad_supports) == 1 << padding
        # Both gate polarities accept every one of their own logical types
        # with exactly the compiler's common 2^nullity raw representatives.
        uniform_fiber = 1 << expected_nullity
        for decorated in (False, True):
            hs = thermal_table(decorated, COLD)
            relative = profile_ratio(counts, good_profile, hs)
            for penalty in (F(1), F(1, 2), COLD):
                assert (uniform_fiber*len(bad_supports)*relative * penalty**12 / uniform_fiber
                        == (1 << padding)*relative*penalty**12)
                results['total_odds_checks'] += 1
        results['supports'] += len(bad_supports)
        results['original_signed_rows'] += len(rows)
        results['flipped_row_right_sides'] += len(switched)
        results['paired_nonempty_ranks'] += 1
    return dict(results)


def single_public_word():
    stats = Counter()
    exponents = {}
    for polarity in (0, 1):
        lift = FlatMatchingCircuitLift([(1, 2, 3, polarity)])
        rows = tuple(lift.signed_rows())
        public, public_errors = hit_profile(rows, lift.public_word)
        assert public == (0, 1208-4*polarity, 152+4*polarity, 432)
        assert intersections(rows, public_errors)
        for x in (0, 1):
            for y in (0, 1):
                values = {0: 0, 1: x, 2: y, 3: (x & y) ^ polarity}
                for common in (0, 1):
                    word = lift.raw_witness(values, common)
                    good, errors = hit_profile(rows, word)
                    assert errors == lift.matching(values) and not intersections(rows, errors)
                    assert good == (4, 1332, 12, 444)
                    stats['one_gate_words'] += 1
        for decorated in (False, True):
            hs = thermal_table(decorated, COLD)
            ratio = profile_ratio(good, public, hs)
            h0,h1,h2,h3 = hs
            assert ratio == h0**4 * h1**(124+4*polarity) * h3**12 / h2**(140+4*polarity)
            exponent = floor_log2(ratio)
            assert exponent == ((-1184, -1189), (-1181, -1187))[decorated][polarity]
            exponents[decorated, polarity] = exponent
    # The first controls have identical 10-gate budgets and opposite promises.
    # The number of matching words includes the entire raw kernel at every list.
    guarded = []
    for clauses in (((1, 2),), ((1,), (-1,))):
        variables, padding = 2, 1
        lift, named, evaluate = flat_guarded_cnf(clauses, variables, padding)
        gates = len(lift.gates)
        rows = tuple(lift.signed_rows())
        assert gates == 10 and len(rows) == 1792*gates
        p, _ = hit_profile(rows, lift.public_word)
        inv = sum(c for x,y,z,c in lift.gates)
        assert p == (0, 1208*gates-4*inv, 152*gates+4*inv, 432*gates)
        lists = set()
        for word in range(1 << (variables+padding+1)):
            values = evaluate(word)
            if not lift.values_ok(values):
                continue
            target = lift.matching(values)
            good, actual = hit_profile(rows, lift.raw_witness(values))
            assert actual == target and target not in lists and not intersections(rows, actual)
            assert good == (4*gates, 1332*gates, 12*gates, 444*gates)
            assert (named in target) == bool(word >> (variables+padding))
            lists.add(target)
            stats['guarded_words'] += 1
        nullity = 3*gates+len(lift.occurrences)+1
        assert 2*lift.fibers-corrected_rank(literal_system(rows), next(iter(lists))) == nullity
        n_matching = len(lists) << nullity
        assert n_matching <= 1 << (8*gates+2)
        native_bounds = []
        for dec in (False, True):
            hs = thermal_table(dec, COLD)
            # Multiplying by the ground-sector multiplicity bounds its normalized
            # probability using only the weight of the one genuine public word.
            upper = n_matching * profile_ratio(good, p, hs)
            assert upper < F(2)**(-1170*gates)
            native_bounds.append(floor_log2(upper))
        guarded.append((len(rows), len(lists), nullity, tuple(native_bounds)))
    return dict(stats), exponents, guarded


if __name__ == '__main__':
    print('Certified thermal base-two floors for both printers', fixed_strength_bounds(), flush=True)
    print('Soft-pair matching-competitor controls', soft_competitors(), flush=True)
    print('Single-public-word weight bound and guarded probability floors', single_public_word(), flush=True)
