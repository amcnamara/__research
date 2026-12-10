"""Independently enumerate the actual configurations on a cyclic port interface."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import forced_tail, physical_pins, ring_grid
from check_joined_planar_sat_boundary_multiplicities import (
    draw_by_old_enumeration, independent_old_prices, joined_diamonds, partial_field,
)
from check_odd_planar_reference_sectors_and_original_sat_words import make_law, old_temperature_weights
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import CyclicSpinLaw, NumberedCyclicSAT, PieceCactus
from joining_planar_sat_ground_counts_at_received_cuts import JoinedSpinLaw, PieceTree, cut_partitions
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


def disconnected_class():
    # The three length-two paths put 0 and 1 in one cut class without an internal edge.
    graph = nx.MultiGraph()
    for j in range(3):
        middle = 2 + j
        a, b, c = range(5 + 3*j, 8 + 3*j)
        graph.add_edges_from(((0, middle), (middle, 1), (middle, a),
                              (a, b), (a, c), (b, c), (b, c)))
    return graph


def port_tuple(join, old):
    return tuple(sum(((old >> v) & 1) << j for v, j in p.port_index.items()) for p in join.pieces)


def total_by_ports(join, *, omit=()):
    totals = {}
    for states in product(*(range(len(p.values)) for p in join.pieces)):
        terms = [p.values[s] for p, s in zip(join.pieces, states, strict=True)]
        terms.extend(join.seam_price(a, b, states[a], states[b]) for a, b in join.tree.edges()
                     if tuple(sorted((a, b))) not in omit)
        totals[states] = sum(e for e, _ in terms), prod(c for _, c in terms)
    return totals


def minimizing_law(sectors):
    floor = min(e for e, _ in sectors.values())
    count = sum(c for e, c in sectors.values() if e == floor)
    return {x: Fraction(c, count) for x, (e, c) in sectors.items() if e == floor}


def check_ports():
    states_checked = words_checked = cases = 0
    for graph in (joined_diamonds(3), joined_diamonds(2), disconnected_class()):
        classes = dict(cut_partitions(graph))["two-edge cuts"]
        if len(graph) == 14:
            assert (0, 1) in classes and not graph.has_edge(0, 1)
        fields = (0, partial_field(graph, set(range(4)), seam=37))
        for field in fields:
            law = make_law(CyclicSpinLaw, graph, field, Fraction(1, 256))
            incumbent = make_law(JoinedSpinLaw, graph, field, law.q)
            join = PieceCactus(law, "two-edge cuts", classes)
            join.prepare()
            independent = {}
            prices = independent_old_prices(law)
            for word, (energy, count) in enumerate(prices):
                states = port_tuple(join, word)
                if states not in independent or energy < independent[states][0]:
                    independent[states] = energy, count
                elif energy == independent[states][0]:
                    independent[states] = energy, count + independent[states][1]
            assert total_by_ports(join) == independent
            truth = minimizing_law(independent)
            assert (join.floor, join.count) == (law.floor, law.g) == (incumbent.floor, incumbent.g)
            for states in independent:
                probability = Fraction(1)
                for site, neighbors, choices in reversed(join.steps):
                    weights = choices[tuple(states[i] for i in neighbors)]
                    probability *= Fraction(weights[states[site]], sum(weights))
                assert probability == truth.get(states, 0)
            if len(graph) == 12:
                assert not PieceTree(law, "two-edge cuts", classes).pieces
                assert len(incumbent.join.pieces) == 1
                opened = minimizing_law(total_by_ports(join, omit={(0, 2)}))
                tv = sum(abs(truth.get(s, 0) - opened.get(s, 0)) for s in truth.keys() | opened.keys()) / 2
                assert tv == (1 if field else Fraction(33, 34))
                if field:
                    q = grid_weight(COLD_CELL)**(2*law.N+31)
                    open_count = 554872233690
                    lower = Fraction(join.count, join.count+(1 << law.N)*q) * open_count / ((1 << (law.N-12))*q)
                    assert 2**3718 < lower < 2**3719
                print("three diamonds, field, exact floor and count, closed/open port supports, TV",
                      field.bit_count(), join.floor, join.count, len(truth), len(opened), tv, flush=True)
            if len(graph) == 14:
                assert any(len(p.components) > 1 for p in join.pieces)
                assert max(map(len, join.seams.values())) == 2
                assert any(len(p.port_index) == 1 and len(p.components) == 1
                           and p.components[0].half_edges == 3 for p in join.pieces)
            for seed in range(6):
                assert prices[join.draw_old(Random(seed))][0] == join.floor
            states_checked += len(independent)
            words_checked += len(prices)
            cases += 1
    print("cut partitions and fields, enumerated old words and distinct exact joint sectors",
          cases, words_checked, states_checked, flush=True)


def alternating_ring(length):
    if length % 2 or length < 4:
        raise ValueError("the alternating ring requires even length at least four")
    graph = joined_diamonds(length)
    high = {v for v in graph if (v//4) % 2 == 0}
    field = sum(1 << v for v in high)
    reversed_ports = (1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6)
    reflected = sum(((37 >> i) & 1) << j for i, j in enumerate(reversed_ports))
    assert reflected == 1154
    for i, (u, v) in enumerate(graph.edges()):
        if u in high and v in high:
            mark = 4095
        elif u in high:
            mark = 37
        elif v in high:
            mark = reflected
        else:
            mark = 0
        field |= mark << (len(graph)+12*i)
    return graph, field


def every_opening():
    for length in (4, 6, 12, 32):
        graph, field = alternating_ring(length)
        law = make_law(CyclicSpinLaw, graph, field, Fraction(1, 256))
        join = law.join
        assert (join.floor, join.count) == (-105*length, 1458**length)
        if length > 4:
            continue
        retained = minimizing_law(total_by_ports(join))
        assert retained == {(0, 3, 0, 3): 1}
        seams = sorted(tuple(sorted(pair)) for pair in join.tree.edges())
        for mask in range(1, 1 << length):
            omitted = {e for i, e in enumerate(seams) if mask >> i & 1}
            sectors = total_by_ports(join, omit=omitted)
            opened = minimizing_law(sectors)
            assert retained.keys().isdisjoint(opened.keys())
            hit = len({u for e in omitted for u in e if u % 2 == 0})
            assert sectors[0, 3, 0, 3][0] >= min(e for e, _ in sectors.values()) + hit
    print("every opening on four alternating diamonds, 15/15 disjoint; exact counts through 32 diamonds",
          flush=True)


def thermal_ports(q=Fraction(1, 2)):
    graph = joined_diamonds(3)
    field = partial_field(graph, set(range(4)), seam=37)
    law = make_law(CyclicSpinLaw, graph, field, q)
    join = law.join
    expected = defaultdict(Fraction)
    for word, mass in enumerate(old_temperature_weights(law)):
        expected[port_tuple(join, word)] += mass
    bonds = []
    for i in range(len(law.ends)):
        mark = (law.field >> (law.n + 12*i)) & 4095
        bonds.append([sum(c*q**e for e, c in Counter(local_prices(mark, a, b)).items())
                      for a, b in product((0, 1), repeat=2)])
    local = []
    for p, edges in zip(join.pieces, join.internal, strict=True):
        table = defaultdict(Fraction)
        for x in range(1 << len(p.nodes)):
            old = sum(((x >> j) & 1) << v for j, v in enumerate(p.nodes))
            state = sum(((old >> v) & 1) << j for v, j in p.port_index.items())
            mass = q**(-old.bit_count() - 4*(old & field).bit_count())
            for i in edges:
                u, v = law.ends[i]
                mass *= bonds[i][2*((old >> u) & 1) + ((old >> v) & 1)]
            table[state] += mass
        local.append(table)
    internal = {e for edges in join.internal for e in edges}
    openings = {i: Fraction() for i in range(len(law.ends)) if i not in internal}
    without = {}
    for states, target in expected.items():
        old = sum(((s >> j) & 1) << v for p, s in zip(join.pieces, states, strict=True)
                  for v, j in p.port_index.items())
        mass = prod(t[s] for t, s in zip(local, states, strict=True))
        opened = mass
        for i, (u, v) in enumerate(law.ends):
            if i not in internal:
                weight = bonds[i][2*((old >> u) & 1) + ((old >> v) & 1)]
                openings[i] += target / weight
                mass *= weight
                if {u, v} != {0, 9}:
                    opened *= weight
        assert mass * q**(-law.floor) == target
        without[states] = opened
    all_mass, open_mass = sum(expected.values()), sum(without.values())
    tv = sum(abs(v/all_mass - without[s]/open_mass) for s, v in expected.items()) / 2
    assert tv > 0 and law.relative_mass(Fraction(1, 10**100)) == all_mass
    races = {tuple(sorted(law.ends[i])): max(bonds[i])*value/all_mass for i, value in openings.items()}
    assert races[0, 9] == races[1, 4] and 1 < races[5, 8] < races[0, 9]
    for a, b in join.tree.edges():
        open_states = total_by_ports(join, omit={tuple(sorted((a, b)))})
        minimum = min(e for e, _ in open_states.values())
        ways = sum(g for e, g in open_states.values() if e == minimum)
        table = join.seams[min(a, b), max(a, b)][0][3]
        seam_floor = min(e for e, _ in table)
        leading = max(c for e, c in table if e == seam_floor)
        assert minimum + seam_floor == law.floor-1
        assert Fraction(leading*ways, law.g) == (Fraction(6445, 408) if 0 in (a, b) else Fraction(1, 17))
    print("thermal port sums, q, opening TV, expected global trials, optimal one-seam trials (marked/clean)",
          len(expected), q, float(tv), float((law.g+(1 << law.N)*q)/all_mass),
          float(races[0, 9]), float(races[5, 8]), flush=True)


def grid_cycle(height, length):
    if length < 3:
        raise ValueError("the cyclic fixture uses at least three bricks")
    core = ring_grid(height)
    base = len(core)
    _, b, c = sorted(core[0])
    core.remove_edges_from(((0, b), (0, c)))
    core.add_edges_from(((0, base), (base, base+1), (base+1, 0), (base, b), (base+1, c)))
    left, right = len(core), len(core)+1
    # The two subdivided edges share a face at an unchanged cubic vertex.
    center = 3
    for tip, endpoint in zip((left, right), sorted(core[center])[:2], strict=True):
        core.remove_edge(center, endpoint)
        core.add_edges_from(((center, tip), (tip, endpoint)))
    graph = nx.Graph()
    size = len(core)
    for i in range(length):
        graph.add_edges_from((u+i*size, v+i*size) for u, v in core.edges())
    graph.add_edges_from((right+i*size, left+((i+1) % length)*size) for i in range(length))
    high = {v for v in graph if (v//size) % 2}
    field = partial_field(graph, high, seam=37)
    assert nx.check_planarity(graph)[0] and set(dict(graph.degree()).values()) == {3}
    return graph, field, size


def growing():
    for h, length in ((1, 4), (2, 4), (3, 6)):
        graph, field, size = grid_cycle(h, length)
        parts = dict(cut_partitions(graph))
        assert len(parts["bridges"]) == 1
        assert parts["two-edge cuts"] == tuple(tuple(range(i*size, (i+1)*size)) for i in range(length))
        law = make_law(CyclicSpinLaw, graph, field, Fraction(1, 2**(40*len(graph))))
        assert law.join.width == 2 and law.price <= 7 and law.uncut >= length
        assert all(len(p.port_index) == 2 for p in law.join.pieces)
        assert law.energy(law.ground_word(Random(6052))) == law.floor
        whole = make_law(JoinedSpinLaw, graph, field, law.q)
        assert len(whole.join.pieces) == 1 and (whole.floor, whole.g) == (law.floor, law.g)
        piece, = whole.join.pieces
        assert piece.sections[0].groups == ((),)
        width = piece.sections[0].charts[0].width
        local_charts = [chart for block in law.join.pieces for component in block.components
                        for section in component.sections for chart in section.charts]
        whole_charts = piece.sections[0].charts
        def stored(charts):
            return sum(2*len(choices) for chart in charts for _, _, choices in chart.steps)
        port_weights = sum(len(weights) for _, _, choices in law.join.steps for weights in choices.values())
        print("grid cycle height, length, sites, uncut, field, new/whole price, whole fill width",
              h, length, len(graph), law.uncut, min(field.bit_count(), law.N-field.bit_count()),
              law.price, whole.price, width, flush=True)
        print("cyclic local width, retained choice weights in cyclic/whole",
              max(chart.width for chart in local_charts), stored(local_charts)+port_weights, stored(whole_charts),
              flush=True)
    thin = joined_diamonds(5)
    assert fill_order(nx.Graph(thin))[1] <= 3
    print("thin five-diamond ring ordinary width", fill_order(nx.Graph(thin))[1], flush=True)


def numbered_ring():
    old = joined_diamonds(3)
    rich, _ = triangle_rich_cubic(old)
    field = partial_field(old, set(range(4)), seam=37)
    for decorated in (False, True):
        case = independent_set_print(rich, decorated, repeats=1, seed=753900+decorated)
        pins = physical_pins(case, case.frame(field, Random(51273)))
        receiver = NumberedCyclicSAT(case.native.printed)
        ref = receiver.condition(receiver.read_pins(pins))
        law = ref.spins
        assert isinstance(law.join, PieceCactus) and law.join.width == 2
        original = {mask: v for v, mask in enumerate(case.masks)}
        names = [original[ref.bundles[ref.nodes[i]]] for i in range(law.n)]
        actual = {tuple(sorted((names[u], names[v]))) for records in law.join.seams.values()
                  for u, v, _, _ in records}
        assert actual == {(0, 9), (1, 4), (5, 8)}
        assert (law.floor, law.g) == (-241, 105378373008)
        samples = (law.ground_word(Random(51845)), forced_tail(law), draw_by_old_enumeration(law, Random(5670)))
        costs = []
        for j, logical in enumerate(samples):
            named = ref.lift(law.parities(logical), Random(65219+j))
            assert errors_at(receiver.fibers.records, named).bit_count() == ref.loss_shift + law.energy(logical)
            cost, word = receiver.native.complete(named)
            assert case.from_physical(word) == named and all(word[v] == b for v, b in pins.items())
            assert literal_loss(case.native.printed, word, set(word)) == cost
            costs.append((law.energy(logical)-law.floor, cost))
        print("received shuffled print, layout, pivots, literal clauses, physical pins, three (gap,cost)",
              decorated, len(receiver.fibers.records), len(case.native.printed), len(pins), costs, flush=True)


if __name__ == "__main__":
    check_ports()
    every_opening()
    thermal_ports()
    thermal_ports(grid_weight(COLD_CELL))
    growing()
    numbered_ring()
