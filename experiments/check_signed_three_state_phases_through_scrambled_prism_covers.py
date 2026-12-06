"""Check ternary phase recovery and the odd-sheet obstruction on actual signed clauses."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from binary_subclauses_by_the_signed_types_in_a_received_sat_prism import binary_word_by_type
from affine_tables_after_signed_fork_cycles import affine_fork_word
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from check_three_actual_matching_colors_on_hidden_prism_words import work_from_rows
from check_typed_binary_choices_on_frozen_prism_covers import frozen_base, frozen_cover
from check_two_sheet_roles_on_a_genuine_unsatisfiable_prism_base import (
    connected_lift_of_sheets, minimal_seven_site_source, occurrence_graph, proper_five_base,
)
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from full_support_on_regular_column_directions import echelon
from normal_satellite_algorithms import determinant_mod
from near_optimal_binary_words_on_signed_sources import odd_truth_witness
from one_positive_seed_in_the_signed_sat_ring import read_gate
from projected_clause_labels_on_the_compact_sat_source import tuple_price_enclosure
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word
from three_state_phases_from_unordered_signed_sat_prism_clauses import three_state_word
from ternary_edge_factors_from_signed_sat_clauses import edge_source_word
from two_point_clause_roles_on_the_received_signed_sat_prism import signed_clause_types, two_point_roles


def cyclic_triple(base):
    result = []
    for row, label in zip(base, signed_clause_types(base), strict=True):
        for phase in range(3):
            lifted = []
            for j, lit in enumerate(row):
                sign = label >> j & 1
                v = 3 * (abs(lit) - 1) + 1 + (phase + sign - j) % 3
                lifted.append(v if lit > 0 else -v)
            result.append(tuple(lifted))
    return tuple(result)


def incidence_matrix(rows):
    names = sorted({abs(lit) for row in rows for lit in row})
    scopes = [set(map(abs, row)) for row in rows]
    return [[int(v in scope) for v in names] for scope in scopes]


def rank_after_join_deletion():
    triple = cyclic_triple(proper_five_base())
    original = incidence_matrix(triple)
    # Omit the join row and one translation column. Choose a square full-rank minor.
    reduced = [row[1:] for row in original[1:]]
    _, selected = echelon(zip(*reduced), len(reduced), 3)
    square = [reduced[j] for j in selected]
    assert len(selected) == 26 and determinant_mod(square, 3) in (1, 2)
    return [j + 1 for j in selected], determinant_mod(square, 3)


def scrambled_cover(layers, seed=5251905, independent=False):
    base = proper_five_base()
    triple = cyclic_triple(base)
    rows = connected_lift_of_sheets(triple, 3, layers, seed, join_edge=(0, abs(triple[0][0])))
    rng = Random(seed)
    orders = {row: rng.sample(range(3), 3) for row in base}
    fiber = lambda v: 1 + (v - 1) // (3 * layers)
    gauges = {v: rng.randrange(2) for v in range(1, 10)}
    sites = list(range(1, 27 * layers + 1))
    if independent:
        names = dict(zip(sites, rng.sample(sites, len(sites)), strict=True))
        flips = {v: rng.randrange(2) for v in sites}
    else:
        names = {v: v for v in sites}
        flips = {v: gauges[fiber(v)] for v in sites}
    result = []
    for row in rows:
        old = tuple(fiber(abs(v)) * (1 if v > 0 else -1) for v in row)
        order = rng.sample(range(3), 3) if independent else orders[old]
        result.append(tuple(names[abs(row[j])] * (-1 if (row[j] < 0) ^ flips[abs(row[j])] else 1)
                            for j in order))
    rng.shuffle(result)
    return tuple(result)


def protected_cover(layers, seed=5251915):
    triple = cyclic_triple(proper_five_base())
    template = protected_template(triple)
    template[0] = template[0][::-1]
    template[1] = template[1][1:] + template[1][:1]
    rows = connected_lift_of_sheets(template, 3, layers, seed, join_edge=(0, abs(triple[0][0])))
    rng = Random(seed)
    sites = list(range(1, 27 * layers + 1))
    names = dict(zip(sites, rng.sample(sites, len(sites)), strict=True))
    switched = {v: names[v] * rng.choice((1, -1)) for v in sites}
    return tuple(tuple(switched[abs(lit)] * (1 if lit > 0 else -1) for lit in row) for row in rows)


def protected_template(triple):
    rng = Random(5251910)
    orders = [rng.sample(range(3), 3) for _ in range(15)]
    return [tuple(row[j] for j in orders[i // 3]) for i, row in enumerate(triple)]


def exhaustive_binary_control():
    template = protected_template(cyclic_triple(proper_five_base()))
    labels = signed_clause_types(template)[2:]
    rows = template[2:]
    keys = sorted(set(labels))
    assert binary_word_by_type(rows, types=labels) is None
    names = {abs(v) for row in rows for v in row}
    count = 0
    for slots in product(range(3), repeat=len(keys)):
        chosen = dict(zip(keys, slots, strict=True))
        pairs = [tuple(v for i, v in enumerate(row) if i != chosen[t]) for row, t in zip(rows, labels, strict=True)]
        assert named_two_sat(names, pairs) is None
        count += 1
    return count


def growing_far_base(layers):
    added = [list(scope) for scope in combinations(range(8, 13), 3) if scope != (8, 9, 10)]
    for old, new in ((11, 6), (12, 7)):
        row = next(r for r in added if old in r)
        row[row.index(old)] = new
    template = minimal_seven_site_source() + tuple(map(tuple, added))
    return connected_lift_of_sheets(template, 1, layers, 5251924, join_edge=(19, 10))


def far_base_checks():
    core = minimal_seven_site_source()
    candidates = (dict(enumerate(bits, 1)) for bits in product((0, 1), repeat=7))
    minimizer = min(candidates, key=lambda word: loss(core, word))
    assert loss(core, minimizer) == 1
    results = []
    for k in (1, 3, 7):
        base = growing_far_base(k)
        assert len(base) == 20 * k and set(Counter(abs(v) for row in base for v in row).values()) == {5}
        original = incidence_matrix(base)
        assert len(echelon(original, 12 * k, 3)[1]) == 12 * k - 1
        if k == 1:
            intact = tuple(row for row in base if row != (10, 11, 12))
            assert len(intact) == 19 and len(echelon(incidence_matrix(intact), 12, 3)[1]) == 11
        upper = {v: minimizer.get(1 + (v - 1) // k, 1) for v in range(1, 12 * k + 1)}
        assert loss(base, upper) == k
        triple = cyclic_triple(base)
        assert nx.is_connected(occurrence_graph(triple)) and binary_word_by_type(triple) is None
        prior = independent_majority_word(triple)
        assert loss(triple, prior) >= 3 * k
        rng = Random(5251927 + k)
        names = rng.sample(range(1, 36 * k + 1), 36 * k)
        switched = [0] + [v * rng.choice((1, -1)) for v in names]
        hidden = [tuple(switched[abs(v)] * (1 if v > 0 else -1) for v in rng.sample(row, 3)) for row in triple]
        rng.shuffle(hidden)
        record = {}
        word = three_state_word(hidden, record=record)
        assert word is not None and loss(hidden, word) == 0 and record["nullity"] <= 3
        results.append((len(base), len(triple), record["nullity"], record["trials"], loss(triple, prior)))
    return results


def measured_full_prices():
    rate = Fraction(2, 14_895_000)
    rep = 2 * 10**18
    mean = rep * rate
    floor = 184_000_000_000
    assert mean > floor and floor // 3 > 25 + 1810 * (2**25 - 1) + 3500
    bad = mean / (mean - floor)**2 + Fraction(1, 2**99)
    fair = Fraction(27065987806868645, 2**58)
    lower = fair - (15 * bad + Fraction(200, 2**25)) / 2 - Fraction(1, 10**9)
    nearest = tuple_price_enclosure((8_936_999, 0, 1), rep)[0] - Fraction(32, 2**25)
    assert min(nearest, lower) > Fraction(3, 32)
    return rate, float(nearest), float(lower)


def local_ternary_checks():
    tested = rainbow = constant = 0
    for signs in product(range(2), repeat=3):
        for c in product(range(3), repeat=3):
            adjusted = tuple((v - s) % 3 for v, s in zip(c, signs, strict=True))
            for order in permutations(range(3)):
                assert sum(adjusted[i] for i in order) % 3 == sum(adjusted) % 3
                tested += 1
            if sum(adjusted) % 3 == 0:
                if len(set(adjusted)) == 3:
                    assert all(any((v == t) ^ s for v, s in zip(c, signs, strict=True)) for t in range(3))
                    rainbow += 1
                else:
                    assert len(set(adjusted)) == 1
                    constant += 1
    assert rainbow == 48 and constant == 24 and tested == 1296
    assert {(sign + (1 - 2 * sign) * 2) % 3 for sign in (0, 1)} == {2}
    return tested, rainbow, constant


def certificate_tests():
    scores = []
    for base in (proper_five_base(), frozen_base()):
        triple = cyclic_triple(base)
        assert nx.is_connected(occurrence_graph(triple))
        before, after = {}, {}
        assert loss(triple, three_state_word(triple, record=before)) == 0 and before["method"] == "ordered"
        assert loss(triple, three_state_word(triple, record=after, try_ordered=False)) == 0
        d_base = len(incidence_matrix(base)[0]) - len(echelon(incidence_matrix(base), 3 * len(base) // 5, 3)[1])
        assert after["nullity"] <= 3 * d_base
        assert binary_word_by_type(triple) is None
        scores.append((len(base), d_base, after["nullity"]))
    # The prior even cover has a repeated scope with opposite row sums modulo three.
    hostile = frozen_cover(1, 5251851)
    observed = {}
    assert three_state_word(hostile, record=observed) is None and not observed["consistent"]
    assert loss(hostile, binary_word_by_type(hostile)) == 0
    return scores


def growing_tests():
    results = []
    for k in (1, 3, 5, 9):
        for independent in (False, True):
            rows = scrambled_cover(k, independent=independent)
            observed = {}
            good = three_state_word(rows, record=observed)
            assert good is not None and loss(rows, good) == 0
            assert observed["method"] == "unordered" and observed["rainbow"] and observed["nullity"] == 1
            binary = binary_word_by_type(rows)
            previous = independent_majority_word(rows) if binary is None else binary
            if not independent:
                assert binary is None and two_point_roles(rows) is None
                assert loss(rows, previous) >= 3 * k
            results.append((len(rows), independent, observed["trials"], binary is not None, loss(rows, previous)))
    return results


def hostile_ordering_tests():
    results = []
    for k in (1, 3, 7):
        rows = protected_cover(k)
        details = {}
        word = three_state_word(rows, record=details)
        assert loss(rows, word) == 0 and details["method"] == "unordered"
        assert details["nullity"] == 1 and details["rainbow"]
        assert binary_word_by_type(rows) is None and two_point_roles(rows) is None
        results.append((k, loss(rows, independent_majority_word(rows))))
    return results


def independently_scrambled_large_case():
    rows = scrambled_cover(27, independent=True)
    assert binary_word_by_type(rows) is None
    previous = loss(rows, independent_majority_word(rows))
    audit = {}
    word = three_state_word(rows, record=audit)
    assert previous > 0 and word is not None and loss(rows, word) == 0 and audit["nullity"] == 1
    return len(rows), previous, audit["trials"]


def previous_reader_controls():
    source = protected_cover(1)
    assert odd_truth_witness(source) is None
    small_ring = encode(source).rows
    _, work = work_from_rows(source)
    checks = ((edge_source_word, source, "two distinct scopes"), (edge_source_word, small_ring, "exchange"),
              (affine_fork_word, Counter(small_ring), "spare port"), (read_gate, work, "one"))
    errors = []
    for reader, data, fragment in checks:
        try:
            reader(data)
        except ValueError as exc:
            assert fragment in str(exc), str(exc)
            errors.append(str(exc))
        else:
            raise AssertionError("the prior solver unexpectedly accepted the new input")
    return errors, sum(all(v > 0 for v in row) for row in work)


if __name__ == "__main__":
    print("Independent determinant after deleting the join row", rank_after_join_deletion(), flush=True)
    print("All local signed phase and slot checks", local_ternary_checks(), flush=True)
    print("Base and cyclic nullities, existing even-cover counterexample", certificate_tests(), flush=True)
    print("Coherent and independently switched, reordered and numbered covers", growing_tests(), flush=True)
    print("Protected 43-row tests with independently changed clause slots", hostile_ordering_tests(), flush=True)
    print("Every typewise binary rule checked separately", exhaustive_binary_control(), flush=True)
    print("Growing far bases, triple-cover nullities and prior losses", far_base_checks(), flush=True)
    print("Fully independent larger ordering", independently_scrambled_large_case(), flush=True)
    print("Complete repeated prices on the measured center", measured_full_prices(), flush=True)
    print("Earlier delta, affine-fork and single-seed input tests", previous_reader_controls(), flush=True)
