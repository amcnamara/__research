"""Reconstruct and rescore measured SAT choices on the original registered signed layouts."""

from collections import defaultdict

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import (
    acquired, different_basis, measurement, original_cost, respects,
)
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from coupled_lane_choices_on_measured_planar_sat_words import MeasuredBankCut
from exchanging_equally_measured_sites_on_a_planar_sat_word import exchanged_exterior
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def complete_and_check(cut, mask, rows, pins):
    native = cut.repair.reader.native
    cost, word = native.complete(cut.exterior(mask))
    assert cost == original_cost(native, word) == cut.cost(mask)
    assert respects(word, rows) and all(word[v] == bit for v, bit in pins.items())
    return word


def connected_equality(layout):
    native = layout.reader.native
    rows = list(layout.observations(12))
    for a, b in zip(layout.order, layout.order[1:]):
        rows.append(measurement(native, (layout.choices[a][0], layout.choices[b][0]), 0))
    rows = different_basis(rows, 50821)
    repair = MeasuredNativeRepair(layout.reader, layout.pins, rows)
    canonical = repair.repair()
    assert exchanged_exterior(repair, canonical) == (canonical.word, ())
    cut = MeasuredBankCut(repair)
    assert not cut.full and len(cut.moves) == 1 and cut.moves[0].bit_count() == 76
    returned = cut.best_mask()
    assert returned == 1 and (cut.cost(0), cut.cost(returned)) == (380, 304)
    words = [complete_and_check(cut, m, rows, layout.pins) for m in (0, returned)]
    pivots, _, clauses, costs = checked_repeated_words(native, layout.ref.pinned, 107, words)
    assert (pivots, costs) == (14345, (40660, 32528))
    print('equivalent 38 choices', native.decorated, repair.rank, clauses, costs, flush=True)


def measured_factors(layout, factors, variables, depth, colors):
    """Write physical parity observations. The solver receives neither factors nor color classes."""
    native = layout.reader.native
    groups = sorted(layout.order)
    if len(factors) + (variables + 4)//5 > len(groups):
        raise ValueError("the host has too few bundles for the displayed prices and neutral copies")
    thick = set(layout.order[:depth])
    fixed, copies = [], defaultdict(list)
    for k, v in enumerate(groups):
        lanes = layout.mixed[v]
        comp = layout.choices[v][2][0]
        banks = [lanes[:15], lanes[15:]]
        if comp in {site for site, _ in banks[0]}:
            banks.reverse()
        # The first bank has no distinguished site. Its three disjoint four-slot lists
        # isolate different colors even at the two endpoints of an ordinary star.
        runs = []
        baseline = set()
        for bank in banks:
            pure = sorted((lit for lit in bank if lit[0] != comp), key=lambda p: layout.layers[p[0]])
            baseline.update(pure[:2 + int(v in thick)])
            runs.append(pure[3:])
        runs[0] = runs[0][4*colors[v]:4*colors[v]+4]
        settings = {}
        def assign(bank, entries):
            assert len(entries) <= len(runs[bank])
            for lit, entry in zip(runs[bank], entries):
                settings[lit] = entry
        if k < len(factors):
            kind, i, j, weight = factors[k]
            if kind == 'edge':
                assign(0, [(i, 0), (j, 0)] * weight)
                assign(1, [(i, 1), (j, 1)] * weight)
            elif kind == 'unary':
                assign(0, [(i, j)] * weight)
                assign(1, [(i, j)] * weight)
            else:
                raise ValueError("unknown factor")
        else:
            start = 5*(k-len(factors))
            assign(1, [(i, 0) for i in range(start, min(variables, start+5)) for _ in range(2)])
        for lit in lanes:
            if lit in settings:
                i, sign = settings[lit]
                copies[i].append((lit, sign))
            else:
                fixed.append(measurement(native, (lit,), int(lit in baseline)))
    rows = list(fixed)
    for group in copies.values():
        first, offset = group[0]
        rows.extend(measurement(native, (first, lit), sign ^ offset) for lit, sign in group[1:])
    assert len(copies) == variables
    return rows, copies


def raw_field(mask, preferences, edges):
    return sum(((mask >> i) & 1) != sign for i, sign in enumerate(preferences)) + sum(
        weight for i, j, weight in edges if ((mask >> i) ^ (mask >> j)) & 1)


def cycle_control(layout):
    # Four runs of lengths 6, 2, 2 and 6 on a connected 16-cycle.
    preferences = [0]*6 + [1]*2 + [0]*2 + [1]*6
    n = len(preferences)
    edges = [(i, (i+1) % n, 2) for i in range(n)]
    factors = [('edge', i, j, w) for i, j, w in edges]
    factors += [('unary', i, bit, 1) for i, bit in enumerate(preferences)]
    colors = nx.coloring.greedy_color(layout.graph, strategy='saturation_largest_first')
    assert max(colors.values()) <= 2
    total = 14345
    thick = next(t for t in range(39) if
                 (sum(layout.floor(t, opposite=False))+12)*107*16 < 45*total
                 <= (sum(layout.floor(t, opposite=False))+16)*107*16)
    rows, copies = measured_factors(layout, factors, n, thick, colors)
    scrambled = different_basis(rows, 376931)
    repair = MeasuredNativeRepair(layout.reader, layout.pins, scrambled)
    cut = MeasuredBankCut(repair)
    assert cut.full and len(cut.moves) == n
    assert repair.fiber.logical_count == 1
    assert exchanged_exterior(repair, repair.repair()) == (cut.base, ())

    lookup = {sum(1 << lit[0] for lit, _ in group): i for i, group in copies.items()}
    order = [lookup[change] for change in cut.moves]
    # The last physical occurrence of each phase is an aligned neutral copy.
    assert all(((cut.base >> lit[0]) & 1) == (lit[1] ^ offset)
               for group in copies.values() for lit, offset in group)
    def convert(mask):
        return sum(((mask >> v) & 1) << j for j, v in enumerate(order))
    cheap = 0, (1 << n)-1, convert(sum(s << i for i, s in enumerate(preferences)))
    baseline = sum(layout.floor(thick, opposite=False))
    assert len(cut.interactions) == 16
    for choice in cheap:
        assert cut.cost(choice) == baseline + 16
        assert all(cut.cost(choice ^ (1 << j)) > cut.cost(choice) for j in range(n))
    returned = cut.best_mask()
    assert cut.cost(returned) == baseline + 12
    assert MeasuredBankCut(MeasuredNativeRepair(layout.reader, layout.pins, rows)).best_mask() == returned
    counts = [raw_field(x, preferences, edges) for x in range(1 << n)]
    assert min(counts) == 6 and all(cut.cost(convert(x)) == baseline + 2*e for x, e in enumerate(counts))
    native = layout.reader.native
    words = [complete_and_check(cut, m, scrambled, layout.pins) for m in (*cheap, returned)]
    assert all(respects(w, rows) for w in words)
    reports = [checked_repeated_words(native, layout.ref.pinned, 107, words[j:j+2]) for j in (0, 2)]
    assert all(p == total for p, _, _, _ in reports)
    prices = reports[0][-1] + reports[1][-1]
    assert prices == tuple(cut.cost(m)*107 for m in (*cheap, returned))
    assert 16*prices[-1] < 45*total <= 16*min(prices[:-1])
    print('coupled 16-cycle', native.decorated, 'thick, baseline, rank', thick, baseline, repair.rank,
          'full words / row count', prices, reports[0][2], flush=True)


if __name__ == '__main__':
    for decorated in (False, True):
        received = acquired(decorated)
        connected_equality(received)
        cycle_control(received)
