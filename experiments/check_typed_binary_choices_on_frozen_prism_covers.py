"""Recover binary subclauses on connected covers with intact odd-parity scopes."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from binary_subclauses_by_the_signed_types_in_a_received_sat_prism import binary_word_by_type
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from check_two_sheet_roles_on_a_genuine_unsatisfiable_prism_base import (
    all_word_losses, connected_lift_of_double, minimal_seven_site_source, occurrence_graph,
)
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from frozen_cells_for_ordered_binary_projections import critical_rows, peel_priority
from near_optimal_binary_words_on_signed_sources import odd_truth_witness
from projected_clause_labels_on_the_compact_sat_source import tuple_price_enclosure
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word
from two_literal_priorities_on_ordinary_covers import (
    degree_biased_order, highest_degree_pairs, priority_pairs, selected_pair, verified_word,
)
from two_point_clause_roles_on_the_received_signed_sat_prism import signed_clause_types, two_point_roles


def parity_packet(sites):
    return tuple(literal_row(sites, corner) for corner in (0, 3, 5, 6))


def frozen_base():
    joins = tuple((sign * 11, sign * 12, v) for sign, v in zip(
        (1, -1, 1, -1, 1), (6, 7, 8, 9, 10), strict=True))
    return minimal_seven_site_source() + parity_packet((8, 9, 10)) + joins


def frozen_double():
    base = frozen_base()
    types = signed_clause_types(base)
    # Only the fixture generator sees these choices and sheet numbers.
    drops = {0: 2, 2: 0, 3: 2, 4: 2, 5: 0, 6: 0, 7: 0}
    rows = []
    for row_id, (row, label) in enumerate(zip(base, types, strict=True)):
        delta = [0, 0, 0]
        if row_id < 11:
            retained = [j for j in range(3) if j != drops[label]]
            pattern = [0, 0, 0]
            pattern[retained[-1]] = 1
            if row_id in (1, 3):
                pattern = [0, 1, int(row[2] > 0)]
            delta = [bit ^ (lit < 0) for bit, lit in zip(pattern, row, strict=True)]
        for sheet in (0, 1):
            sites = [2 * abs(lit) - 1 + (sheet ^ d) for lit, d in zip(row, delta, strict=True)]
            rows.append(tuple(v if lit > 0 else -v for v, lit in zip(sites, row, strict=True)))
    return tuple(rows)


def frozen_cover(layers, seed):
    double = frozen_double()
    graph = occurrence_graph(double)
    bridges = set(map(frozenset, nx.bridges(graph)))
    # Keep the repeated core pair and the four parity rows intact in every layer.
    site = next(abs(v) for v in double[0] if frozenset((-1, abs(v))) not in bridges)
    return connected_lift_of_double(double, layers, seed, join_edge=(0, site))


def local_prices():
    packet = parity_packet((1, 2, 3))
    hist = Counter()
    for drops in product(range(3), repeat=4):
        pairs = tuple(selected_pair(row, abs(row[j])) for row, j in zip(packet, drops, strict=True))
        hist[verified_word(packet, pairs) is not None] += 1
    assert hist == {False: 9, True: 72}
    for order in permutations((1, 2, 3)):
        pairs = priority_pairs(packet, order)
        assert verified_word(packet, pairs) is None
        for bits in product((0, 1), repeat=3):
            assert loss(pairs, dict(zip((1, 2, 3), bits, strict=True))) == 1
    for bits in product((0, 1), repeat=3):
        if sum(bits) % 2:
            word = dict(zip((1, 2, 3), bits, strict=True))
            assert len(critical_rows(packet, word)) == 3 and len(peel_priority(packet, word)[1]) == 3
    return hist


def local_pattern_sets():
    possible = 0
    for mask in range(128):
        words = {w for w in range(1, 8) if mask >> (w - 1) & 1}
        pair_exists = any(all(w & (7 ^ (1 << j)) for w in words) for j in range(3))
        closed = set(words)
        while True:
            extra = {(a & b) | (a & c) | (b & c) for a, b, c in combinations(closed, 3)}
            if extra <= closed:
                break
            closed.update(extra)
        assert pair_exists == (0 not in closed) == (not {1, 2, 4} <= words)
        possible += pair_exists
    assert possible == 112
    return possible


def fixture_scores():
    base = frozen_base()
    hist = all_word_losses(base)
    assert sum(hist.values()) == 4096 and min(hist) == 1
    assert set(Counter(abs(v) for row in base for v in row).values()) == {5}
    initial = independent_majority_word(base)
    base_loss = loss(base, initial)
    assert base_loss > 0 and binary_word_by_type(base) is None
    results = []
    for k in (1, 2, 5, 17, 31):
        rows = frozen_cover(k, 5251850 + k)
        obs = {}
        word = binary_word_by_type(rows, record=obs)
        assert word is not None and loss(rows, word) == 0
        assert two_point_roles(rows) is None and odd_truth_witness(rows) is None
        assert highest_degree_pairs(rows) is None
        order = degree_biased_order(rows, 100, Random(5251860 + k))
        assert verified_word(rows, priority_pairs(rows, order)) is None
        assert len(peel_priority(rows, word)[1]) >= 6 * k
        for slot in range(3):
            assert verified_word(rows, tuple(selected_pair(r, abs(r[slot])) for r in rows)) is None
        prior = independent_majority_word(rows)
        assert all(b == initial[(v - 1) // (2 * k) + 1] for v, b in prior.items())
        assert loss(rows, prior) == 2 * k * base_loss
        # An arbitrary new numbering and per-site sign gauge preserve the acquired types.
        rng = Random(5251880 + k)
        sites = list(word)
        names = rng.sample(sites, len(sites))
        rename = {v: n * rng.choice((1, -1)) for v, n in zip(sites, names, strict=True)}
        switched = [tuple(rename[abs(lit)] * (1 if lit > 0 else -1) for lit in r) for r in rows]
        assert signed_clause_types(switched) == signed_clause_types(rows)
        second = binary_word_by_type(switched)
        assert second is not None and loss(switched, second) == 0
        results.append((k, len(rows), obs["types"], obs["binary_calls"], obs["dropped"], loss(rows, prior)))
    return sorted(hist.items()), results


def full_prices():
    # One old miss per twenty clauses, carried to its failed antipodal low.
    rate = Fraction(2, 20 * 331_000)
    mean = 10**18 * rate
    floor = 184_000_000_000
    last_exponent = 25 + 1810 * (2**25 - 1)
    assert floor // 3 > last_exponent + 3500
    missed = mean / (mean - floor)**2 + Fraction(1, 2**99)
    fair = Fraction(27065987806868645, 2**58)
    exact_and_truncated = fair - (15 * missed + Fraction(200, 2**25)) / 2 - Fraction(1, 10**9)
    denominator = 20 * 198_600
    nearest = tuple_price_enclosure((denominator - 1, 0, 1), 10**18)[0] - Fraction(32, 2**25)
    assert min(nearest, exact_and_truncated) > Fraction(3, 32)
    return rate, float(nearest), float(exact_and_truncated)


if __name__ == "__main__":
    print("All 81 independent choices, 48 ordered scores and four frozen cores", local_prices(), flush=True)
    print("Seven-pattern subsets admitting a truthful majority closure", local_pattern_sets(), "of 128", flush=True)
    print("Base loss histogram and acquired degrees, choices and compared losses", fixture_scores(), flush=True)
    print("Complete-repetition prices at the prior center", full_prices(), flush=True)
