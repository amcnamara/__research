"""Verify the dyadic price intervals, old centers and the conditioned two-bank calculation."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

import networkx as nx

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_positive_noise_on_shared_odd_right_labels import diagnostic_tuple
from odd_right_labels_for_conditioned_folded_sat_queries import folded_right_bit, project
from optimized_pivot_prices_for_odd_sat_characters import (
    ALL_HOT, CUTOFF, FAIL_START, PASS_END, all_hot_error, minority_word, optimal_bank_price,
    price_error, quiet_interval, reference_price, signed_cycle,
)


def certified_thresholds():
    assert 1 << 1_403_677 < 7**500_000 < 1 << 1_403_678
    cases = ((41_536_700_000, 41_536_700_000, 41_536_700_000),
             (41_969_400_000, 41_969_400_000, 41_969_400_000),
             (PASS_END, 10**10, PASS_END), (FAIL_START, FAIL_START, ALL_HOT))
    results = []
    for mean, lo, hi in cases:
        q_lo, q_hi = quiet_interval(mean)
        error = price_error(lo, hi)
        low = reference_price(q_hi)-error
        high = reference_price(q_lo)+error
        fixed = F(15, 4)*(1-q_hi)-error
        results.append((mean, *map(float, (q_lo, q_hi, low, high, fixed))))
        if mean == cases[0][0]:
            assert high < F(2809703, 10**6) and fixed > F(359995, 10**5)
        elif mean == cases[1][0]:
            assert low > F(2812888, 10**6)
        elif mean == PASS_END:
            assert high < F(2812385, 10**6) < CUTOFF
        else:
            assert low > F(2812526, 10**6) > CUTOFF
    assert reference_price(F())-all_hot_error(ALL_HOT) > F(2817119, 10**6)
    return results


def signed_centers():
    rng = Random(670781)
    tested = clauses = 0
    for n in (9, 19, 47, 101):
        for center_name, center_rule in (("majority", majority_word), ("minority", minority_word)):
            limit = (2 if center_name == "majority" else 5)*n
            for count in (0, 1, n-1, n+1, limit-1, limit):
                rows = signed_cycle(n, count, center_name)
                named = {abs(lit) for row in rows for lit in row}
                witness = {site: int(center_name == "minority" or site <= n) for site in named}
                assert all(any(witness[abs(lit)] != (lit < 0) for lit in row) for row in rows)
                assert set(Counter(abs(lit) for row in rows for lit in row).values()) == {5}
                assert len({tuple(map(abs, row)) for row in rows}) == len(rows) == 5*n
                graph = nx.Graph()
                graph.add_edges_from((abs(a), abs(b)) for a, *pair in rows for b in pair)
                assert nx.is_connected(graph)
                center = center_rule(rows)
                assert set(center.values()) == {0}
                images = rng.sample(sorted(named), len(named))
                frame = {i: v if rng.getrandbits(1) else -v for i, v in zip(sorted(named), images)}
                physical = [tuple(frame[abs(v)]*(-1 if v < 0 else 1) for v in row) for row in rows]
                rng.shuffle(physical)
                after = center_rule(physical)
                assert all(after[abs(v)] == (v < 0) for v in frame.values())
                assert sum(all(after[abs(v)] == (v < 0) for v in row) for row in physical) == count
                tested += 1
                clauses += len(rows)
    return tested, clauses


def conditional_slot(labels, domain, projection, f, rate):
    # Enumerate all optional flips on the support. First-mask parity has two equiprobable values.
    live = [y for y in labels if (f >> projection[y]) & 1]
    forced = sum(1 << y for y in labels if y not in live)
    failed = F()
    for flags in product((0, 1), repeat=len(live)):
        mass = rate**sum(flags) * (1-rate)**(len(live)-sum(flags))
        change = forced | sum(bit << y for y, bit in zip(live, flags))
        for first in (0, 1 << labels[0]):
            if not folded_right_bit(labels, domain, first) and not folded_right_bit(labels, domain, first^change):
                failed += mass/2
    return failed, len(live)


def shared_left_prices():
    labels, domain, target = diagnostic_tuple(2)
    results = []
    for rate in (F(1, 4), F(1, 8), F(1, 2**25)):
        pairs = []
        for indices in product(range(3), repeat=2):
            projection = {y: project(y, indices) for y in labels}
            for f in range(1, 8):   # Folded nonconstant representatives, paired with their complements.
                probabilities = []
                for table in (f, f ^ 15):
                    actual, eligible = conditional_slot(labels, domain, projection, table, rate)
                    sign = 2*((table >> target) & 1)-1
                    assert actual == (1+sign*(1-2*rate)**eligible)/4
                    probabilities.append(actual)
                pairs.append(probabilities)
        joint = sum(optimal_bank_price(a, b) for a, b in pairs)/len(pairs)
        pooled = optimal_bank_price(*(sum(column)/len(pairs) for column in zip(*pairs)))
        assert joint != pooled
        results.append((str(rate), len(pairs), float(joint), float(pooled)))
    return results


if __name__ == "__main__":
    print("Mean missed clauses, quiet interval, optimized per-pivot interval, fixed-pivot lower bound")
    for record in certified_thresholds():
        print(*record)
    print("Connected gauged signings and verified original clauses", signed_centers())
    print("Noise, shared questions, conditional minimum, pooled-marginal countercontrol", shared_left_prices())
