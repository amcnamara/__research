"""Check cancellation of forced quartic disk errors on a printed Fano chain."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

import networkx as nx

from four_class_fano_cells import (
    compile_cell, compile_paired_cells, crossing, sharing_components, solve, table_for,
)
from high_load_fano_ports import PrintedSharing, available_packets
from selecting_the_planar_fano_boundary_orders import (
    RotationOracle, cell_costs, cyclic_order, four_orders, minimum_orders, parity_cycle,
)
from shared_fano_nae_exteriors import fails, wire_packets


def cancelling_rows(seed=None, switched=True):
    """Four main articulation banks and four private rim-helper banks."""
    banks = available_packets(8)
    joins = []
    for phase in ((1, 1, 1, 1), (-1 if switched else 1, 1, 1, 1)):
        tips = []
        for a, b in ((0, 2), (1, 3)):
            left = [banks[a].pop() for _ in range(3)]
            right = [banks[b].pop() for _ in range(3)]
            joins.extend((x, y, phase[a]*phase[b]) for x, y in product(left, right))
            tips.append(left[0])
        joins.append((*tips, phase[0]*phase[1]))
    for i in range(4):
        main = [banks[i].pop(), banks[(i+1) % 4].pop()]
        helper = [banks[4+i].pop() for _ in range(3)]
        joins.extend((x, y, 1) for x, y in product(main, helper))
    assert [len(bank) for bank in banks] == [0]*4 + [5]*4
    assert len(joins) == 62
    return wire_packets(16, joins, seed)


def exact_pair(table):
    cells = compile_paired_cells(table)
    assert len(cells) == 2
    for cell in cells:
        diagonals = [e for e in ((0, 2), (1, 3)) if cell.pairs.get(e)]
        assert not cell.defect and len(diagonals) <= 1
        assert not diagonals or not any(cell.spokes)
    for s, value in table.items():
        assert sum(cell.energy(s) for cell in cells) == value
    return cells


def rational_tables():
    signs = list(product((1, -1), repeat=4))
    # Independent crossing coefficients and quartic, with an asymmetric rim.
    for a, b, c in product(range(-2, 3), repeat=3):
        u, v, q = Fraction(a, 2), Fraction(b, 3), Fraction(c, 4)
        table = {s: Fraction(5, 11) + u*s[0]*s[2] + v*s[1]*s[3] + q*prod(s)
                 + sum(Fraction(i+1, 7)*s[i]*s[(i+1) % 4] for i in range(4))
                 for s in signs}
        exact_pair(table)
    return 125*len(signs)


def read_cells(model):
    parts = sharing_components(model)
    graph = nx.Graph()
    for i, joins in enumerate(parts):
        graph.add_edges_from((-i-1, v) for j in joins for v in (j.u, j.v))
    hubs = [v for v in graph if v < 0 and graph.degree(v) == 4]
    assert len(parts) == 6 and len(hubs) == 2
    main = set(graph[hubs[0]])
    assert main == set(graph[hubs[1]])
    ring = nx.Graph()
    for i, joins in enumerate(parts):
        hub = -i-1
        packet_graph = nx.Graph((j.left, j.right) for j in joins)
        if hub in hubs:
            bridge, = nx.bridges(packet_graph)
            packet_graph.remove_edge(*bridge)
            halves = list(nx.connected_components(packet_graph))
            assert len(halves) == 2
            assert all(nx.is_isomorphic(packet_graph.subgraph(half), nx.complete_bipartite_graph(3, 3))
                       for half in halves)
        else:
            assert nx.is_isomorphic(packet_graph, nx.complete_bipartite_graph(2, 3))
            ends = main.intersection(graph[hub])
            assert len(ends) == 2 and len(graph[hub]) == 3
            helper, = set(graph[hub])-main
            assert graph.degree(helper) == 1
            ring.add_edge(*ends)
    rim, = nx.cycle_basis(ring)
    order = cyclic_order(rim)
    assert len(order) == 4
    oracle = RotationOracle(graph)
    admissible = [(a, b) for a, b in product(four_orders(main), repeat=2)
                  if oracle.test(dict(zip(hubs, (a, b))))]
    assert admissible == [(order, order)]
    tables = [table_for(parts[-hub-1], order) for hub in hubs]
    choices, separate, embedding = minimum_orders(
        graph, {hub: cell_costs(table, order) for hub, table in zip(hubs, tables)})
    assert all(choices[h] == order for h in hubs) and separate == 3
    embedding.check_structure()
    return parts, graph, hubs, order, tables


def inconsistent_classes(model, active):
    # A nonstandard port profile forces a failed literal row in its own
    # packet. Check the induced lower bound for every seven-copy class word.
    profiles = {r: [] for r in active}
    for packet, (root, _) in zip(model.packets, model.roots):
        if root in profiles:
            profiles[root].append(packet)
    count = 0
    for packets in profiles.values():
        sites = sorted({v for packet in packets for v in packet.ports})
        assert len(packets) == 8 and len(sites) == 7
        possible = Counter()
        for bits in product((0, 1), repeat=len(sites)):
            word = dict(zip(sites, bits))
            mixed = 0
            for packet in packets:
                shifts = {word[v] ^ b for v, b in zip(packet.ports, packet.profile)}
                mixed += len(shifts) == 2
            possible[mixed] += 1
        assert possible[0] == 2 and min(k for k in possible if k) == 3
        count += sum(possible.values()) - possible[0]
    return count


def check_fixture(seed, switched, exhaustive_rows):
    model = PrintedSharing(cancelling_rows(seed, switched))
    parts, graph, hubs, main, tables = read_cells(model)
    # Every printed sign/label switch induces a common gauge on the four classes.
    first, second = tables
    flip_sites = [i for i in range(4) if all(
        second[s] == first[tuple(-x if j == i else x for j, x in enumerate(s))]
        for s in first)]
    if switched:
        assert len(flip_sites) == 1
    else:
        assert first == second
    cells = [compile_cell(table, True) for table in tables]
    signed_errors = []
    for cell, table in zip(cells, tables):
        errors = {(cell.energy(s)-loss)*prod(s) for s, loss in table.items()}
        error, = errors
        assert abs(error) == cell.defect == Fraction(3, 2)
        signed_errors.append(error)
    combined = abs(sum(signed_errors))
    assert combined == (0 if switched else 3)
    assert all(sum(c.energy(s) for c in cells) == first[s]+second[s]+sum(signed_errors)*prod(s)
               for s in first)
    exact_pair({s: first[s]+second[s] for s in first})
    rim = []
    for i, joins in enumerate(parts):
        if -i-1 in hubs:
            continue
        scope = tuple(graph[-i-1])
        table = table_for(joins, scope)
        assert Counter(table.values()) == {0: 6, 1: 2}
        endpoints = [v for v in scope if v in main]
        for signs in product((1, -1), repeat=2):
            spins = dict(zip(endpoints, signs))
            assert min(table[tuple(spins.get(v, h) for v in scope)] for h in (1, -1)) == 0
        rim.append((scope, table))
    active = tuple(sorted(v for v in graph if v > 0))
    assert len(active) == 8
    attained = Counter()
    native_at_projected = {}
    row_checks = 0
    for i, signs in enumerate(product((1, -1), repeat=len(active))):
        spins = dict(zip(active, signs))
        boundary = tuple(spins[v] for v in main)
        rim_loss = sum(table[tuple(spins[v] for v in scope)] for scope, table in rim)
        true = first[boundary] + second[boundary] + rim_loss
        projected = sum(c.energy(boundary) for c in cells) + rim_loss
        assert projected-true == sum(signed_errors)*prod(boundary)
        attained[true] += 1
        native_at_projected.setdefault(projected, set()).add(true)
        if exhaustive_rows or i % 17 == 0:
            word, loss = model.complete({v: int(s < 0) for v, s in spins.items()})
            assert loss == true
            # complete() itself scores every literal row of this word.
            assert all(abs(lit) in word for row in model.rows for lit in row)
            row_checks += len(model.rows)
    optimum = 3 if switched else 0
    assert min(attained) == min(first[s]+second[s] for s in first) == optimum
    assert min(native_at_projected) == 3
    assert native_at_projected[3] == ({3} if switched else {0, 6})
    broken = inconsistent_classes(model, active)
    result = solve(model.rows, aggregate_errors=True)
    assert Fraction(result["summed_uniform_error"]) == 3
    assert Fraction(result["combined_uniform_error_bound"]) == combined
    assert Fraction(result["coherent_lower_bound"]) == Fraction(result["planar_minimum"])-combined
    if switched:
        assert result["native_loss"] == Fraction(result["coherent_lower_bound"]) == optimum
    assert sum(fails(row, result["word"]) for row in model.rows) == result["native_loss"]
    paired = solve(model.rows, paired_disks=True)
    assert Fraction(paired["paired_disk_error_bound"]) == 0
    assert Fraction(paired["summed_uniform_error"]) == 3
    assert paired["native_loss"] == Fraction(paired["coherent_lower_bound"]) == optimum
    assert Fraction(paired["planar_minimum"]) == optimum
    assert sum(fails(row, paired["word"]) for row in model.rows) == optimum
    return len(model.rows), row_checks+2*len(model.rows), attained, broken


def auxiliary_controls():
    cases = [(crossing(True, seed), 0) for seed in (None, 5, 27)]
    cases.extend((parity_cycle(size, 29), size) for size in (3, 4, 7))
    for rows, size in cases:
        graph = nx.Graph()
        quartets = []
        tables = []
        for i, part in enumerate(sharing_components(PrintedSharing(rows))):
            scope = tuple(sorted({v for j in part for v in (j.u, j.v)}))
            graph.add_edges_from((-i-1, v) for v in scope)
            tables.append((scope, table_for(part, scope)))
            if len(scope) == 4:
                quartets.append(scope)
        assert len(set(quartets)) == len(quartets) == (size or 1)
        assert nx.check_planarity(graph)[0]
        for i, scope in enumerate(quartets):
            graph.add_edges_from((("aux", i), v) for v in scope)
        if size:
            assert nx.is_bipartite(graph)
            assert (len(graph), graph.number_of_edges()) == (4*size, 8*size)
            assert graph.number_of_edges() > 2*len(graph)-4
            assert not nx.check_planarity(graph)[0]
        else:
            assert nx.check_planarity(graph)[0]
            rim = [v for v in graph if graph.degree(v) == 2]
            assert len(rim) == 4
            for v in rim:
                graph.add_edge(*graph[v])
                graph.remove_node(v)
            assert nx.is_isomorphic(graph, nx.octahedral_graph())
        active = sorted({v for scope, _ in tables for v in scope})
        optimum = None
        for signs in product((1, -1), repeat=len(active)):
            spins = dict(zip(active, signs))
            loss = sum(table[tuple(spins[v] for v in scope)] for scope, table in tables)
            if optimum is None or loss < optimum:
                optimum = loss
        assert optimum == (0 if size else 2)
        old = solve(rows, optimize_orders=True)
        paired = solve(rows, paired_disks=True)
        assert paired["auxiliary_disks"] == (0 if size else 1)
        assert Fraction(paired["paired_disk_error_bound"]) == (Fraction(3, 2) if size else 0)
        assert Fraction(paired["coherent_lower_bound"]) == paired["native_loss"] == optimum
        assert paired["native_loss"] == sum(fails(row, paired["word"]) for row in rows)
        assert old["native_loss"] == (0 if size else 3)
    return len(cases)


def main():
    boundaries = rational_tables()
    extra = auxiliary_controls()
    total_checks = total_broken = 0
    witnesses = []
    for switched in (True, False):
        reference = None
        for seed in (None, 17, 29):
            n, checks, histogram, broken = check_fixture(seed, switched, exhaustive_rows=seed is None)
            total_checks += checks
            total_broken += broken
            if reference is None:
                reference = histogram
            assert histogram == reference
        witnesses.append(reference[min(reference)])
    print(f"Six {n:,}-row chains each forced one of nine joint orders. Separate disk errors "
          "sum to 3. The combined bounds for opposite and agreeing signs were 0 and 3.")
    print(f"Verified all 1,536 coherent costs and {total_checks:,} literal row evaluations. "
          f"Paired disks attained minima 3 and 0 with {witnesses[0]} and {witnesses[1]} "
          "minimizing assignments per 256-word fixture.")
    print(f"All {total_broken:,} inconsistent seven-copy profiles forced at least three "
          "packet failures, certifying unrestricted optimality on the fixture.")
    print(f"Reallocated disks reproduced {boundaries:,} rational boundary costs on "
          "125 additional tables.")
    print(f"Checked {extra} auxiliary-disk decisions. All three forced rims improved from "
          "3 to 2; cycles of sizes 3, 4 and 7 failed the bipartite planar edge bound "
          "and recovered optimum 0 on fallback.")


if __name__ == "__main__":
    main()
