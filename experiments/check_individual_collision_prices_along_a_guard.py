"""Check disjoint sets of twelve actual collision pairs on a guarded equality chain."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod

from check_boolean_gates_in_four_lift_matchings import corrected_rank, literal_system
from check_flat_literal_corners_on_matching_gates import histogram_and_errors
from check_native_collision_penalties import channel_weights, integer_table, true_count, weight
from check_sat_loss_at_five_row_junctions import literal_masks
from flat_literal_corners_on_matching_gates import FlatMatchingCircuitLift
from native_collision_penalties import NativeCollisionPenalties
from parity_scores_at_five_row_junctions import COLD, thermal_table


def guard(pads, length):
    y, off = 1, 2
    pad_sites = tuple(range(3, 3 + pads))
    buffers = tuple(range(3 + pads, 3 + pads + length - 1))
    gates = [(y, y, off, 1), *((off, p, 0, 0) for p in pad_sites)]
    first = len(gates)
    gates.extend((v, v, w, 0) for v, w in zip((y, *buffers), (*buffers, 0)))
    gates.append((y, y, y, 0))
    return gates, first, pad_sites, buffers


def collisions(rows, errors):
    by_site = defaultdict(list)
    for index in errors:
        for literal in rows[index]:
            by_site[abs(literal)].append(index)
    return frozenset(pair for members in by_site.values() for pair in combinations(members, 2))


def check_guard(pads, length):
    gates, first, pad_sites, buffers = guard(pads, length)
    lift = FlatMatchingCircuitLift(gates)
    rows = tuple(lift.signed_rows())
    masks = literal_masks(rows)
    system = literal_system(rows)
    base = dict.fromkeys(lift.occurrences, 0)
    base[2] = 1
    assert lift.values_ok(base)
    free = sorted(set(base) - {0})
    assert sum(lift.values_ok({0: 0, **dict(zip(free, bits))})
               for bits in product((0, 1), repeat=len(free))) == 1
    ordinary, good_errors = histogram_and_errors(masks, lift.raw_witness(base))
    rank = corrected_rank(system, set(good_errors))
    assert not collisions(rows, good_errors) and rank is not None
    assert 2 * lift.fibers - rank == 3 * len(gates) + len(lift.occurrences) + 1
    all_sets, syndromes, counts = [], set(), Counter()
    for j in range(length):
        # Flip only this Boolean gate's polarity in the witness constructor.
        # All scores and actual collisions below are measured on the original print.
        trial_gates = list(gates)
        x, y, z, c = gates[first + j]
        trial_gates[first + j] = x, y, z, 1 - c
        trial = FlatMatchingCircuitLift(trial_gates)
        assert trial.modules == lift.modules
        first_group = lift.first_group[first + j]
        expected_groups = {first_group + 4 * clone for clone in range(4)}
        common_set = None
        for bits in product((0, 1), repeat=pads):
            values = {0: 0, 1: 1, 2: 0, **dict(zip(pad_sites, bits))}
            values.update((v, int(i < j)) for i, v in enumerate(buffers))
            assert trial.values_ok(values) and not lift.values_ok(values)
            error_list = None
            for common in (0, 1):
                word = trial.raw_witness(values, common)
                hist, errors = histogram_and_errors(masks, word)
                delta = tuple(a - b for a, b in zip(hist, ordinary))
                assert delta == (2, -6, 6, -2)
                pairs = collisions(rows, errors)
                groups = Counter(a // 4 for a, b in pairs)
                assert len(pairs) == 12 and groups == dict.fromkeys(expected_groups, 3)
                assert all(a // 4 == b // 4 for a, b in pairs)
                if common_set is None:
                    common_set = pairs
                assert pairs == common_set
                if error_list is None:
                    error_list = errors
                assert error_list == errors
                counts["raw"] += 1
                counts["rows"] += len(rows)
            assert error_list not in syndromes and corrected_rank(system, set(error_list)) == rank
            syndromes.add(error_list)
        assert all(common_set.isdisjoint(other) for other in all_sets)
        all_sets.append(common_set)
    assert len(syndromes) == length * 2**pads
    for decorated, t in product((False, True), (Fraction(1, 2), COLD)):
        hs = thermal_table(decorated, t)
        h0, h1, h2, h3 = hs
        r = h0 * h2**3 / (h1**3 * h3)
        assert prod(h**d for h, d in zip(hs, delta)) == r**2 and 0 < r < 1
        # Test the Jensen price with nonconstant positive integer repeat budgets.
        # The cold ratio identity above is tested separately from this small-power control.
        if t == Fraction(1, 2):
            costs = [tuple(1 + (j + a + 2*b) % 3 for a, b in sorted(pairs))
                     for j, pairs in enumerate(all_sets)]
            actual = sum(prod((2 * r**n / (1 + r**(2*n)))**2 for n in prices)
                         for prices in costs)
            budget = sum(map(sum, costs))
            assert actual**length >= length**length * r**(2 * budget)
    counts["syndromes"] = len(syndromes)
    counts["pairs"] = sum(map(len, all_sets))
    return counts


def two_prices():
    base = ((-1, 2, 3), (3, -4, 5), (5, 6, -7))
    gadget = NativeCollisionPenalties(base, 1, 2, pair_repetitions={(0, 1): 2, (1, 2): 3})
    assert gadget.pairs == ((0, 1), (1, 2)) and tuple(gadget.pair_repetitions) == (2, 3)
    rows = tuple(gadget.rows())
    assert rows[:3] == base and len(rows) == 3 + 24 * 5 + 8
    blocks, lo = [], len(base)
    for j, (scope, parity, mid) in enumerate(gadget.channels()):
        n = gadget.pair_repetitions[j // 3]
        block = rows[lo:lo+8*n]
        assert {abs(v) for row in block for v in row} == {*scope, mid}
        assert all(mid in map(abs, row) for row in block)
        blocks.append((mid, block))
        lo += len(block)
    assert rows[lo:] == rows[-8:]
    tested = 0
    for decorated in (False, True):
        hs, _ = integer_table(thermal_table(decorated, Fraction(1, 2)))
        for raw, root in product(range(128), (0, 1)):
            partial = raw | (root << (gadget.reference - 1))
            errors = [(true_count(row, raw) % 2 == 0) ^ root for row in base]
            projected = 1
            for mid, block in blocks:
                projected *= sum(weight(block, partial | (v << (mid - 1)), hs) for v in (0, 1))
            expected = 1
            for (a, b), n in zip(gadget.pairs, gadget.pair_repetitions):
                good, bad = channel_weights(hs, n)
                expected *= bad**3 if errors[a] and errors[b] else good**2 * bad
            assert projected == expected
            tested += 1
    return tested


if __name__ == "__main__":
    total = Counter()
    for pads, length in ((0, 1), (1, 2), (2, 3)):
        total.update(check_guard(pads, length))
    print(f"{total['syndromes']} distinct defective lists and kernel ranks, {total['raw']} raw gauges, "
          f"{total['pairs']} disjoint priced pairs and {total['rows']} literal signed row scores.")
    print(f"{two_prices()} complete conditional comparisons on the two unequal physical pair prices.")
