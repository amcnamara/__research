"""Check every local price on a finite ring and both numbered layouts of the connected covers."""

from collections import Counter
from fractions import Fraction
from itertools import product

import networkx as nx

from adaptive_matching_conflicts_at_forced_sat_nominations import (
    BASE_BREAKS, BASE_CYCLES, base_clause, calibrated_orders, calibrated_schedule,
    face_unit_word, forced_parent, optimal_soft_matching, scope_wise_matching_pair, signal_preserving_schedule,
)
from check_anonymous_parent_and_matched_words_on_consistency_rings import check_schedule, disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_original_sat_bits_in_repeated_bank_signatures import native_samples
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from independent_separating_parities_for_two_scope_sat import read_scopes
from optimal_projected_labels_under_prescribed_sat_ring_matchings import optimal_labels
from projected_clause_labels_on_the_compact_sat_source import gain_coefficients, power_enclosure, tuple_price_enclosure
from reading_variable_consistency_rings_from_signed_sat_clauses import minority_pin, read_ring


def word_labels(word, scopes):
    return {s: sum(word[v] << j for j, v in enumerate(s)) for s in scopes}


def measure(geometry, labels, matching):
    totals, holes, ends = geometry
    pins = {}
    for s, n in totals.items():
        v, = matching.intersection(s)
        h = labels[s]
        assert h not in holes[s]
        if n == 3 and h >> s.index(v) & 1 != minority_pin(holes[s], s.index(v)):
            pins[v] = s
    disagree = {v for v, pair in ends.items() if len({labels[s] >> s.index(v) & 1 for s in pair}) == 2}
    return pins, disagree


def check_pair(rows, layer, parent):
    counts = Counter(rows)
    geometry = read_scopes(counts)
    full, pair = scope_wise_matching_pair(layer, counts, parent)
    assert not loss(rows, full) and not pair[0].intersection(pair[1])
    labels = word_labels(full, geometry[0])
    first, _ = measure(geometry, labels, pair[0])
    second, _ = measure(geometry, labels, pair[1])
    assert set(first.values()).isdisjoint(second.values())
    return len(first), len(second)


def tiny_optima():
    rows = encode([(1, 2, 3), (-1, 2, -3)]).rows
    counts = Counter(rows)
    totals, holes, ends = read_scopes(counts)
    layer = read_ring(counts)
    high = [s for s in totals if totals[s] == 3]
    schedules = []
    for choice in product(*high):
        if len({low for v in choice for low in ends[v] if totals[low] == 2}) == len(high):
            schedules.append(sum(1 << v for v in choice))
    words = comparisons = parents = 0
    for old in product(range(2), repeat=3):
        parent = dict(enumerate(old, 1))
        if loss(layer.old, parent):
            continue
        options = []
        for clause, (filler, excluded) in zip(layer.clauses, layer.fillers, strict=True):
            true = {j for j, a in enumerate(clause) if parent[abs(a.literal)] ^ (a.literal < 0)}
            locals_ = []
            for nom, fill in product(range(1, 7), set(range(8))-excluded):
                if any(nom >> j & 1 and j not in true for j in range(3)):
                    continue
                w = {v: fill >> j & 1 for j, v in enumerate(filler)}
                for j, a in enumerate(clause):
                    b = parent[abs(a.literal)]
                    w[a.x], w[a.y], w[a.z] = b ^ a.flips[0], b ^ a.flips[1], (nom >> j & 1) ^ a.flips[2]
                locals_.append(w)
            options.append(locals_)
        best = len(high)+1
        for patches in product(*options):
            full = {v: b for p in patches for v, b in p.items()}
            assert not loss(rows, full)
            exceptions = sum(1 << v for s in high for k, v in enumerate(s) if minority_pin(holes[s], k) != full[v])
            best = min(best, min((exceptions & schedule).bit_count() for schedule in schedules))
            words += 1
            comparisons += len(schedules)
        cost, matching, output = optimal_soft_matching(layer, counts, parent)
        bad, disagrees = measure((totals, holes, ends), word_labels(output, totals), matching)
        assert best == cost == len(bad) and not disagrees and not loss(rows, output)
        check_pair(rows, layer, parent)
        parents += 1
    return len(schedules), parents, words, comparisons


def covers(blocks, physical_checks=False):
    old = forced_parent(blocks)
    assert len(old)*3 == 125*blocks and len(set(old)) == len(old)
    assert set(Counter(abs(v) for r in old for v in r).values()) == {5}
    graph = nx.Graph()
    for a, b, c in old:
        graph.add_edges_from(((abs(a), abs(b)), (abs(b), abs(c))))
    assert nx.is_connected(graph)
    assert len(BASE_BREAKS) == 125 and all(sorted(t) == list("01234") for t in BASE_CYCLES)
    orders = calibrated_orders(old, blocks)
    system = encode(old, occurrence_orders=orders)
    for v, cycle in system.rings.items():
        k, v0 = divmod(v-1, 25)
        if v0 in (0, 3, 6):
            sink = 3*(39*k)+v0//3
            guard = cycle[(cycle.index(sink)+1) % len(cycle)]//3
            row = old[guard]
            assert row[0] == -v and row[1:] == (v+1, v+2)
    counts = Counter(system.rows)
    assert len(counts) == 20*len(old) and set(counts.values()) == {1}
    geometry = read_scopes(counts)
    totals, holes, ends = geometry
    assert len(ends) == 500*blocks and len({frozenset(s) for s in ends.values()}) == len(ends)
    layer = read_ring(counts)
    zero = {abs(v): 0 for row in layer.old for v in row}
    schedule = calibrated_schedule(system, blocks)
    full_zero, _ = layer.extend(zero, schedule=schedule)
    assert not loss(system.rows, full_zero)
    labels = word_labels(full_zero, totals)
    flagged, initial = measure(geometry, labels, schedule)
    assert len(flagged) == blocks and not initial
    assert {v % 4 for v in flagged} == {3}
    assert Counter(base_clause((v-1)//12, blocks) for v in flagged) == {j: blocks//3 for j in (1, 40, 79)}
    repaired = {}
    for v, high in flagged.items():
        labels[high] ^= 1 << high.index(v)
        repaired[v] = high
        bad, disagrees = measure(geometry, labels, schedule)
        assert set(bad) == flagged.keys()-repaired.keys() and disagrees == repaired.keys()
    if blocks == 3:
        assert optimal_labels(counts, schedule)[0] == blocks
        price, _, output = optimal_soft_matching(layer, counts, zero)
        assert price == blocks and not loss(system.rows, output)
    opposite = [tuple(-a for a in row) for row in old]
    twin = encode(opposite, occurrence_orders=orders)
    assert all(tuple(map(abs, r)) == tuple(map(abs, s)) for r, s in zip(system.rows, twin.rows, strict=True))
    twin_layer = read_ring(Counter(twin.rows))
    one = {abs(v): 1 for row in twin_layer.old for v in row}
    bright, good = twin_layer.extend(one, matched=True)
    check_schedule(twin.rows, bright, good)
    native = []
    for input_ring in (system, twin):
        hidden, names = disguise(input_ring.rows, 81931+blocks)
        read = read_ring(Counter(hidden))
        parent = face_unit_word(read.old)
        word, _ = read.extend(parent)
        assert not loss(read.old, parent) and not loss(hidden, word)
        costs = check_pair(hidden, read, parent)
        if input_ring is system:
            assert min(costs) >= blocks
        renamed, _ = disguise(input_ring.old, 69185+blocks)
        assert not loss(renamed, face_unit_word(renamed))
        if physical_checks:
            n = len(word)
            named = {j*n+v-1: word[abs(w)] ^ (w < 0) for v, w in names.items() for j in range(2)}
            native.append(native_samples(scopes(input_ring.rows), named, n, 16, 896))
    if physical_checks:
        policy = {tuple(v-1 for v in s): h for s, h in labels.items()}
        native.append(physical(scopes(system.rows), [policy, policy], 16, 896, 3, target=min(flagged)-1))
    return blocks, len(old), len(counts), len(ends), (len(flagged), 0), native


def prices():
    h, gains = gain_coefficients()
    eta = Fraction(1, 1 << 25)
    gap = Fraction(12, 12500)
    floors = [h-gains[0]*power_enclosure(base, u, 90)[1]-32*eta
              for base, u in ((1-gap, 10000), (1-gap**2/8, 65000000))]
    assert floors[0] > Fraction(9389257, 10**8) and floors[1] > Fraction(9381602, 10**8)
    cutoff = Fraction(3, 32)
    table = {}
    for b in (0, 28356, 28421, 28422, 28488, 100000):
        d = 100000-b
        lo, hi = tuple_price_enclosure((50000000-d, 0, d), 10000, 58)
        table[b] = lo, hi
    assert table[28356][0]-32*eta > cutoff and table[28488][1]+32*eta < cutoff
    assert table[28421][0] > cutoff > table[28422][1]
    assert table[0][0]-32*eta > Fraction(938927, 10**7)
    return [float(v) for v in floors], [(b, float(l), float(r)) for b, (l, r) in table.items()]


if __name__ == "__main__":
    print("Exact fiber words against every tiny matching", tiny_optima(), flush=True)
    print("Matched covers, all pin budgets and scored native words",
          [covers(k, k == 3) for k in (3, 6, 9, 30)], flush=True)
    print("Unweighted optional-noise envelopes and original cutoff", prices())
    old = forced_parent(3)
    natural = encode(old)
    layer = read_ring(Counter(natural.rows))
    plant = dict.fromkeys(natural.rings, 0)
    matched, bad = signal_preserving_schedule(natural, plant)
    w, _ = layer.extend(plant, schedule=matched)
    assert len(bad) == 16 and not loss(natural.rows, w)
    assert optimal_soft_matching(layer, Counter(natural.rows), plant)[0] == 16
    print("Uncalibrated clause order, minimum exceptions on the zero fiber", len(bad))
