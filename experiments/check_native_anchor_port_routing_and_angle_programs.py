"""Test port traffic and programmed rotations on actual received rows."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import factorial, pi, sin
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_whole_component_pivot_laws import cycle_clique
from realizing_odd_words_on_covers_of_whole_components import (
    honest_cover, identical_charge, native_decoded_word, twisted_cover,
)
from recovering_signed_five_row_paths import recover_printed_junctions
from routing_named_words_through_native_anchor_ports import program_rotations, route_named_word
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def verify_program(word, groups, radix):
    phases = 0
    for group in groups:
        for v in range(group.first_name, group.first_name + group.size):
            phase = group.phase_in_pi_units(v)
            assert word[v] <= phase <= word[v] + Fraction(1, radix - 1)
            phases += 1
    assert phases == len(word)
    return phases


def finite_programs():
    cases = atom_checks = 0
    for n in range(1, 9):
        for z in range(1 << n):
            word = {j + 1: (z >> j) & 1 for j in range(n)}
            for count in sorted({1, (n + 1) // 2, n}):
                groups = program_rotations(word, count, digit_bits=3)
                atom_checks += verify_program(word, groups, 8)
                cases += 1
    # With radix 256 the union bound over the three variables of every native
    # row and Markov's inequality leave failure below 1/32, even when m=25S.
    assert 800 * Fraction(22 ** 2, 7 ** 2 * 4 * 255 ** 2) < Fraction(1, 32)
    return cases, atom_checks


def exhaustive_solver(received):
    source, decorated, mapping = recover_printed_junctions(received)
    names = sorted({abs(v) for row in source for v in row})
    assert len(names) <= 6
    words = (dict(zip(names, bits)) for bits in product(range(2), repeat=len(names)))
    best = min(words, key=lambda w: literal_score(source, w))
    cost = literal_score(source, best)
    return _physical_word(received, source, decorated, mapping, best, cost)


def check_delivery(rows, decorated, rng, solver, expected=None):
    _, _, blocks = print_native(rows, decorated)
    received, _ = transformed([r for block in blocks for r in block], rng)
    routed = route_named_word(received, solver)
    score = literal_score(received, routed.word)
    assert expected is None or score == expected
    assert routed.maximum_row_distance <= 5 and routed.largest_edge_load <= 507
    assert routed.one_way_rounds <= 5 * 507 and routed.packet_hops <= 5 * len(received)
    assert set(routed.word) == {abs(v) for row in received for v in row}
    groups = program_rotations(routed.word, max(1, len(routed.word) // 48))
    verify_program(routed.word, groups, 256)
    measured = {}
    rotation_rng = Random(19 * len(received) + int(decorated))
    for group in groups:
        for v in range(group.first_name, group.first_name + group.size):
            phase = group.phase_in_pi_units(v)
            measured[v] = int(rotation_rng.random() < sin(pi * float(phase) / 2) ** 2)
    measured_score = literal_score(received, measured)
    if score == 0:
        assert 32 * measured_score < 3 * len(rows)
    return (len(received), len(routed.word), score, measured_score,
            routed.largest_edge_load, routed.one_way_rounds)


def physical_routing():
    rng = Random(136029)
    dense = [tuple(v * sign for v, sign in zip((1, 2, 3), signs))
             for signs in product((-1, 1), repeat=3)]
    records = []
    for decorated in (False, True):
        records.append(check_delivery([(1, 2, 3)] * 8, decorated, rng, exhaustive_solver, 0))
        records.append(check_delivery(dense, decorated, rng, exhaustive_solver, 1))
    base = cycle_clique(3, True, 15)
    perfect, _, _, _ = honest_cover(base)
    twist = twisted_cover(base, perfect.layers)
    for member, expected in ((perfect, 0), (twist, None)):
        grafted, _ = identical_charge(member, nx.complete_graph(4))
        rows = grafted.print_rows()
        for decorated in (False, True):
            records.append(check_delivery(rows, decorated, rng,
                                          lambda r: native_decoded_word(r)[0], expected))
    return records


def gate_apply(amps, control, target, kind):
    out = [0] * len(amps)
    for x, val in enumerate(amps):
        bit = (x >> target) & 1
        if kind == 0:
            y = x ^ (((x >> control) & 1) << target)
            out[y] += 5 * val
        elif kind == 1:
            out[x] += 3 * val
            out[x ^ (1 << target)] += (-4 if bit else 4) * val
        else:
            phase = -1 if ((x >> control) & 1) and bit else 1
            out[x] += 5 * phase * val
    return out


def edit_cones():
    gates = [(0, 1, 0), (2, 3, 1), (1, 2, 2), (3, 4, 0), (0, 1, 1), (2, 3, 2)]
    start = [1 + (x % 4) for x in range(32)]
    baseline = start
    for a, b, gate in gates:
        baseline = gate_apply(baseline, a, b, gate)
    tests = 0
    for size in range(3):
        for changes in combinations(range(len(gates)), size):
            alt = start
            affected = set()
            for j, (a, b, gate) in enumerate(gates):
                if j in changes or a in affected or b in affected:
                    affected.update((a, b))
                alt = gate_apply(alt, a, b, (gate + int(j in changes)) % 3)
            free = [v for v in range(5) if v not in affected]
            for bits in product(range(2), repeat=len(free)):
                states = [x for x in range(32) if all(((x >> v) & 1) == t
                                                       for v, t in zip(free, bits))]
                assert sum(baseline[x] ** 2 for x in states) == sum(alt[x] ** 2 for x in states)
                tests += 1
    return tests


def projected_native_balls():
    from check_realization_of_odd_words_on_whole_component_covers import graph_cycles

    model = graph_cycles(nx.petersen_graph(), 2)
    honest, _, _, _ = honest_cover(model, complete=True)
    twist = twisted_cover(model, honest.layers)
    base_rows = [row for _, _, row in honest.slots]
    literal_checks = ball_checks = 0

    def puncture(rows, root_bit, decorated):
        anchor, _, blocks = print_native(rows, decorated)
        graph = defaultdict(dict)
        for index, row in enumerate((r for block in blocks for r in block), start=1):
            if any(abs(v) == anchor and root_bit != (v < 0) for v in row):
                continue
            for v in row:
                if abs(v) != anchor:
                    graph[abs(v)][-index] = graph[-index][abs(v)] = v < 0
        return anchor, graph, blocks

    def ball(graph, centers, steps):
        seen, front = set(centers), set(centers)
        for _ in range(steps):
            front = {v for u in front for v in graph[u]} - seen
            seen.update(front)
        edges = {(v, w, sign) for v in seen if v > 0 for w, sign in graph[v].items() if w in seen}
        return seen, edges

    for decorated, root in product((False, True), (0, 1)):
        base_anchor, base_graph, base_blocks = puncture(base_rows, root, decorated)
        stride, row_stride = (13, 25) if decorated else (10, 19)
        for cover in (honest, twist):
            raw = cover.print_rows()
            k = cover.layers
            anchor, graph, blocks = puncture(raw, root, decorated)

            def project(v):
                if v < 0:
                    cell, slot = divmod(-v - 1, row_stride)
                    return -(1 + (cell // k) * row_stride + slot)
                if v < anchor:
                    return 1 + (v - 1) // k
                if v == anchor:
                    return base_anchor
                cell, slot = divmod(v - anchor - 1, stride)
                return base_anchor + 1 + (cell // k) * stride + slot

            for j, block in enumerate(blocks):
                for row, expected in zip(block, base_blocks[j // k], strict=True):
                    assert tuple(project(abs(v)) * (-1 if v < 0 else 1) for v in row) == expected
                    literal_checks += len(row)
            for j in range(0, len(raw), 29):
                centers = {abs(v) for v in raw[j]}
                for steps in (2, 4, 6):
                    nodes, edges = ball(graph, centers, steps)
                    old, old_edges = ball(base_graph, {project(v) for v in centers}, steps)
                    assert len(nodes) == len(old) and {project(v) for v in nodes} == old
                    assert {(project(v), project(w), sign) for v, w, sign in edges} == old_edges
                    ball_checks += 1
    return literal_checks, ball_checks


def action_charges():
    tests = 0
    for n in range(1, 9):
        weights = [Fraction(1, j + 2) for j in range(n)]
        action = sum(weights)
        for k in range(n + 1):
            total = 0
            for subset in combinations(weights, k):
                mass = 1
                for w in subset:
                    mass *= w
                total += mass
            assert total <= action ** k / factorial(k)
            tests += 1
    return tests


if __name__ == "__main__":
    print("Dyadic controls and verified local phases", finite_programs())
    print("Literal cover projections and rooted pinned native balls", projected_native_balls())
    print("Signed rows, named outputs, exact and sampled losses, port load and one-way stages",
          physical_routing())
    print("Exact untouched-cone marginals and operator-expansion charges", edit_cones(), action_charges())
