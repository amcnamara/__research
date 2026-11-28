"""Compare compatible thermal disk placements to face walks and literal clause masses."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_ordered_clause_packets_on_planar_faces import (
    bank_mass, black_grid, full_trace_core_sum, literal_bank, pair_rows, print_groups,
)
from ordered_clause_packets_on_planar_faces import OrderedFaceLaw
from planar_face_spin_weights import (
    difference_values, optimal_face_orders, reorder_spin_values,
)
from selecting_the_planar_fano_boundary_orders import cyclic_order, face_orders


def named_index(scope, assignment):
    return sum(assignment[v] << i for i, v in enumerate(scope))


def native_differences(scope, table, order):
    ways = []
    for bits in range(8):
        assignment = {order[0]: 0}
        for i, v in enumerate(order[1:]):
            assignment[v] = assignment[order[i]] ^ ((bits >> i) & 1)
        ways.append(table[named_index(scope, assignment)])
    return tuple(ways)


def exact_price(scope, table, order):
    a, b, c, d, e, f, g, h = native_differences(scope, table, order)
    ratio = F(a * h + c * f, b * g + d * e)
    return max(ratio, 1 / ratio)


def rim_table(scope, preferred, equal_weight):
    table = []
    for mask in range(16):
        bits = {v: (mask >> j) & 1 for j, v in enumerate(scope)}
        table.append(prod(equal_weight if bits[u] == bits[v] else 1
                          for u, v in zip(preferred, preferred[1:] + preferred[:1])))
    return tuple(table)


def incidence_orders(edges, scopes):
    graph = nx.Graph()
    graph.add_edges_from(edges)
    scored = []
    for i, scope in enumerate(scopes, 1):
        graph.add_edges_from((-i, v) for v in scope)
        if len(scope) == 4:
            scored.append(-i)
    return face_orders(graph, scored)


def check_orders(edges, factors):
    scopes = [scope for scope, _ in factors]
    feasible, walks = incidence_orders(edges, scopes)
    orders, optimum = optimal_face_orders(edges, factors)
    quads = [i for i, scope in enumerate(scopes) if len(scope) == 4]
    assert tuple(cyclic_order(orders[i]) for i in quads) in feasible
    direct = [prod(exact_price(*factors[i], o) for i, o in zip(quads, choice)) for choice in feasible]
    assert optimum == min(direct) == prod(exact_price(*factors[i], orders[i]) for i in quads)
    for (scope, table), order in zip(factors, orders):
        placed = reorder_spin_values(scope, table, order)
        for values in product((0, 1), repeat=len(scope)):
            word = dict(zip(scope, values))
            assert placed[named_index(order, word)] == table[named_index(scope, word)]
        if len(scope) == 4:
            assert tuple(difference_values(placed)) == native_differences(scope, table, order)
    return walks, len(feasible), optimum


def abstract_controls():
    # Both four-valent factors see the same four spins. Their three individually
    # attainable orders must coincide up to reversal in any common drawing.
    scope = (1, 2, 3, 4)
    peer = (1, 2, 4, 3)
    factors = [(scope, rim_table(scope, scope, 2)), (peer, rim_table(peer, peer, 2))]
    assert all(check_orders([], [factor])[-1] == 1 for factor in factors)
    walks, feasible, optimum = check_orders([], factors)
    assert feasible == 3 and optimum == F(17, 8)

    # A three-cell ring imposes an even-parity condition on the three choices.
    ring = [(5, 6, 1, 2), (1, 2, 3, 4), (3, 4, 5, 6)]
    valid, _ = incidence_orders([], ring)
    domains = [sorted({choice[i] for choice in valid}) for i in range(3)]
    assert all(len(domain) == 2 for domain in domains) and len(valid) == 4
    rejected = next(choice for choice in product(*domains) if choice not in valid)
    cycle = [(s, rim_table(s, wanted, weight)) for s, wanted, weight in zip(ring, rejected, (2, 3, 4))]
    cycle_walks, cycle_feasible, cycle_cost = check_orders([], cycle)
    assert cycle_cost > 1

    rng = Random(119073)
    generic_walks = 0
    for _ in range(12):
        tables = []
        for s in ring:
            first = [F(rng.randint(1, 23), rng.randint(1, 11)) for _ in range(8)]
            tables.append((s, (*first, *reversed(first))))
        generic_walks += check_orders([], tables)[0]
    # At lower arity the thermal disk is exact for every permitted order.
    assert check_orders([(1, 2)], [((3, 1, 2), (1, 2, 3, 4, 4, 3, 2, 1))])[-1] == 1
    try:
        optimal_face_orders([], [((1, 2, 3), (1,) * 8)] * 3)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a nonplanar K3,3 incidence graph")
    return walks, feasible, optimum, cycle_walks, cycle_feasible, cycle_cost, generic_walks


def native_controls():
    path = (1, 2, 3, 4)
    core = tuple(row for i, (u, v) in enumerate(zip(path, path[1:]))
                 for corner in ((0, 1), (1, 0)) for row in pair_rows(u, v, corner, 5+i))
    groups = print_groups(core, [(path, ("A13",) * 3, 1, 1)])
    original = OrderedFaceLaw(core, groups, allow_repair=True)
    placed = OrderedFaceLaw(core, groups, allow_repair=True, optimize_embedding=True)
    assert original.clauses == placed.clauses and len(placed.clauses) == 67
    assert original.face_values == placed.face_values
    assert (1 << 253) < original.optimal_distortion_fourth < (1 << 254)
    assert 1 < placed.optimal_distortion_fourth < 2
    assert cyclic_order(placed.face_factors[0][0]) == (1, 2, 4, 3)
    feasible, walks = incidence_orders(list(placed.edges), [path])
    assert walks == 24 and feasible == {((1, 2, 3, 4),), ((1, 2, 4, 3),)}

    bank = literal_bank(placed)
    pin_sets = ({}, {0: 1}, {1: 0, 2: 1}, {i: 0 for i in range(len(placed.edges))})
    for pins in pin_sets:
        lo, hi = placed.bounds(pins)
        assert lo <= bank_mass(placed, bank, pins) <= hi
    # All complete assignments of these core differences have the same
    # physical weight by common spin reversal and the free pad symmetries.
    pins = pin_sets[-1]
    sample = placed.draw(Random(501), pins=pins)
    assert set(sample) == {abs(v) for row in placed.clauses for v in row}
    assert all(sample[u] == sample[v] for u, v in placed.edges)
    mask = tuple((sample[u] ^ sample[v]) for u, v in zip(path, path[1:]))
    idx = sum(value << i for i, value in enumerate(mask))
    core_lifts = 1 << (1 + len(placed.free))
    residual_rows = [row for link in placed.sequence for row in link.packet.rows]
    target_mass = bank_mass(placed, bank, pins)
    full_probability = placed.activity ** direct_loss(placed.clauses, sample) / target_mass
    private_probability = placed.activity ** direct_loss(residual_rows, sample) / placed.face_values[0][idx]
    assert private_probability / core_lifts == full_probability

    group, = print_groups(core, [(path, ("B5", "A5", "B5"), 1, 1)])
    a, b, c = group.links
    exact_groups = (replace(group, links=(a, replace(b, helpers=(), rows=b.rows[:4]), c)),)
    prescribed = OrderedFaceLaw(core, exact_groups, allow_repair=True)
    assert prescribed.optimal_distortion_fourth > 1
    try:
        OrderedFaceLaw(core, exact_groups)
    except ValueError as error:
        assert "Pfaffian" in str(error)
    else:
        raise AssertionError("accepted exact contraction in the failing terminal order")
    exact = OrderedFaceLaw(core, exact_groups, optimize_embedding=True)
    assert len(exact.clauses) == 42 and exact.distortion == exact.optimal_distortion_fourth == 1
    assert cyclic_order(exact.face_factors[0][0]) == (1, 2, 4, 3)
    exact_bank = literal_bank(exact)
    assert exact.cold_decision()
    exact_pins = ({}, {1: 0}, {0: 1, 2: 1}, {i: 1 for i in range(len(exact.edges))})
    residual_rows = [row for link in exact.sequence for row in link.packet.rows]
    rng = Random(584193)
    for pins in exact_pins:
        total = bank_mass(exact, exact_bank, pins)
        assert total == exact.partition(pins) == full_trace_core_sum(exact, pins)
        sample = exact.draw(rng, pins=pins)
        assert set(sample) == {abs(v) for row in exact.clauses for v in row}
        fixed = {i: sample[u] ^ sample[v] for i, (u, v) in enumerate(exact.edges)}
        assert all(fixed[i] == bit for i, bit in pins.items())
        literal_idx = sum((sample[u] ^ sample[v]) << i for i, (u, v) in enumerate(zip(path, path[1:])))
        core_probability = exact.partition(fixed) / (total * (1 << (1 + len(exact.free))))
        private_probability = exact.activity ** direct_loss(residual_rows, sample) / exact.face_values[0][literal_idx]
        assert core_probability * private_probability == exact.activity ** direct_loss(exact.clauses, sample) / total

    promises = []
    for reverse in (False, True):
        law = OrderedFaceLaw(*black_grid(1, reverse), optimize_embedding=True)
        assert law.optimal_distortion_fourth == law.distortion == 1
        assert law.partition() == full_trace_core_sum(law, {})
        assert law.partition({0: 1}) == full_trace_core_sum(law, {0: 1})
        assert law.cold_decision() == (not reverse)
        promises.append(len(law.clauses))
    return len(bank) + len(exact_bank), len(pin_sets) + len(exact_pins), tuple(promises), (67, 42), len(exact_pins)


if __name__ == "__main__":
    print("Two-cell and parity-cycle feasible orders, optimal fourth powers, random rotations",
          abstract_controls(), flush=True)
    print("Literal assignments, pinned masses, decision fixture sizes, improved row counts and exact atoms",
          native_controls(), flush=True)
