"""Complete signed replays and an exhaustive three-fill control on the same physical observations."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_balanced_permanent_steps_for_measured_sat_ports import torus
from check_disjoint_name_measurements_on_the_original_sat_prism import check_component_rows
from check_perfect_matchings_from_received_prism_ports import (
    SelectGroundShore, five_graph, logical_ports, observed_ports, setup,
)
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from conditioned_cyclic_planar_sat_spin_words import edge_options
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, FillTable, ReceivedMatchingReference
from reading_independent_set_laws_from_numbered_prism_measurements import PrismConflictLaw
from signed_prism_ports_as_general_perfect_matchings import (
    GeneralMatchingReference, GeneralShore, PortGraph, exact_count,
)
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference


def rejected(action):
    try:
        action()
    except ValueError as error:
        return str(error)
    raise AssertionError("a control unexpectedly entered the prior family")


def projected_masses(ports, roots):
    """Read every perfect matching by the actual first-edge taps."""
    counts = Counter()
    graph = ports.graph
    mate = {}

    def visit(active):
        if not active:
            values = ports.values(mate)
            counts[tuple(values[r] for r in roots)] += 1
            return
        u = min(active, key=lambda v: len(active.intersection(graph[v])))
        for v in active.intersection(graph[u]):
            mate[u], mate[v] = v, u
            visit(active - {u, v})

    visit(set(graph))
    return counts


def local_ports():
    cases = 0
    for k in range(8):
        for target in (0, 1):
            ports = PortGraph()
            if not k and target:
                assert "nullary" in rejected(lambda: ports.add_parity((), 1))
                continue
            ports.add_parity(range(k), target)
            ports.finish()
            expected = {x: 1 for x in product(range(2), repeat=k) if sum(x) % 2 == target}
            assert projected_masses(ports, range(k)) == expected
            cases += 1
    for left, right in product(range(8), repeat=2):
        ports = PortGraph()
        expected = Counter()
        rows = []
        for vertices, shift in [((0, 1, 2), left), ((1, 2, 3), right)]:
            # The high bit selects a private vacant state on a two-port row.
            arity = 2 if shift & 4 else 3
            roots = vertices[:arity]
            entries = {}
            for slot in range(3):
                key = tuple((shift >> i & 1) ^ int(i == slot) for i in range(arity))
                entries[key] = [slot]
            row = FillTable(roots, entries)
            rows.append(row)
            ports.add_row(row)
        ports.add_factor(1, 0, 2)
        ports.add_factor(1, 0, 2)
        ports.add_factor(1, 1, 3)
        ports.finish()
        roots = sorted({r for row in rows for r in row.roots})
        for x in product(range(2), repeat=len(roots)):
            bits = dict(zip(roots, x, strict=True))
            if all(tuple(bits[r] for r in row.roots) in row.words for row in rows):
                expected[x] = 3 if bits[1] else 4
        assert projected_masses(ports, roots) == expected
        cases += 1
    print("exact local parity and signed two-row inventories", cases)


def paired_parity(case, sites, target):
    """One connected saturated component, using only disjoint physical pairs."""
    bundles = []
    for site in sites:
        names, offset = physical_spin_check(case, (site,), 0)
        assert len(names) == 30
        bundles.append(names)
        target ^= offset
    checks = []
    for i, names in enumerate(bundles):
        checks.append(((names[0], bundles[i - 1][1]), target if i == 0 else 0))
        checks.extend(((names[k], names[k + 1]), 0) for k in range(2, 30, 2))
    return tuple(checks)


def diagrams(prism):
    first, _ = logical_ports(prism, nx.petersen_graph(), both=True)
    second, _ = logical_ports(prism, nx.circular_ladder_graph(5), both=True)
    edges = list(prism.edges())
    color = nx.bipartite.color(prism)

    def other(v):
        j = (v - len(prism)) // 12
        return v + (5 if color[edges[j][0]] else -5)

    shift = 0 if color[edges[0][0]] else 5
    return first, [(other(u), other(v), z) for u, v, z in second], len(prism) + shift + 4


def two_shore_input(prism, case, flip, *, join=0):
    first, second, probe = diagrams(prism)
    if join:
        assert not flip
        merged = paired_parity(case, [v for row in first[:join] for v in row[:2]], 0)
        first = first[join:]
    else:
        # One comparison is unused. Only one of the remaining physical targets varies.
        merged = ()
        del first[5]
        i, j, _ = first[12]
        first[12] = i, j, int(flip)
    obs = merged + physical_port_equations(case, first + second)
    names, offset = physical_spin_check(case, (probe,), 0)
    obs += tuple(((names[k], names[k+1]), offset if k == 0 else 0) for k in range(0, 28, 2))
    touched = [v for pair, _ in obs for v in pair]
    assert len(set(touched)) == len(touched) and set(names[-2:]).isdisjoint(touched)
    return obs, names[-2:]


def three_fill_counts(model, equations):
    """Evaluate the logical parity rows on every combination of the three original fillings."""
    law = model.law
    masks = [mask for _, mask, _ in equations]
    target = sum(rhs << k for k, (_, _, rhs) in enumerate(equations))

    def syndrome(bits):
        return sum(((bits & mask).bit_count() % 2) << k for k, mask in enumerate(masks))

    counts = []
    for old in (law.shore, law.shore ^ ((1 << law.n) - 1)):
        terms = []
        for j, (u, v) in enumerate(law.ends):
            fills = edge_options(0, old >> u & 1, old >> v & 1, (0,) * 12)[1][0]
            assert len(fills) == 3
            terms.append([syndrome(w << (law.n + 12*j)) for w in fills])
        states = [syndrome(old)]
        for options in terms:
            states = [pre ^ tag for pre in states for tag in options]
        counts.append(states.count(target))
    return sorted(counts)


def complete(reader, case, pins, obs, model, rng):
    logical = model.logical_draw(rng)
    assert model.law.energy(logical) == model.law.floor
    named = model.fiber.lift(logical, rng)
    short, word = reader.native.complete(named)
    assert short == literal_loss(case.native.printed, word, set(word))
    assert all(word[v] == bit for v, bit in pins.items())
    assert all(word[u] ^ word[v] == target for (u, v), target in obs)
    return word


def check_received(decorated):
    prism, case, reader, pins, repeats = setup(decorated)
    q = grid_weight(COLD_CELL)**repeats
    for graph, options, wanted in [
        (nx.petersen_graph(), {}, 54),
        (five_graph(), {"reverse": {(0, 5), (1, 5)}}, 81),
        (five_graph(), {"relay": (0, 5)}, 66),
    ]:
        obs, _ = observed_ports(prism, graph, case, **options)
        model = GeneralMatchingReference(reader, pins, obs, weight=q)
        actual = [s.mass(exact_count) for s in model.shores]
        assert actual == [wanted] and three_fill_counts(model, model.fiber.logical) == [0, wanted]
        previous = ComparedPrismReference(reader, pins, obs, weight=q)
        assert previous.g == wanted
        if wanted != 66:
            reason = rejected(lambda: ReceivedMatchingReference(reader, pins, obs, weight=q))
            assert ("nonbipartite" if wanted == 54 else "disagree") in reason
        print("Petersen, flipped or relay control", decorated, options, actual)
    obs, _ = observed_ports(prism, five_graph(), case, reverse=(0, 5))
    try:
        GeneralMatchingReference(reader, pins, obs, weight=q)
    except EmptyShore:
        pass
    else:
        raise AssertionError("a single incoherent port should empty both shores")
    records = []
    replay = []
    for flip, join, counts, ones in [
        (False, 0, [54, 99], 117), (True, 0, [0, 72], 0), (False, 5, [99, 891], 396),
    ]:
        obs, query = two_shore_input(prism, case, flip, join=join)
        model = GeneralMatchingReference(reader, pins, obs, weight=q)
        assert check_component_rows(reader, model.ref, obs) == len(model.fiber.logical)
        rejected(lambda: ReceivedMatchingReference(reader, pins, obs, weight=q))
        rejected(lambda: PrismConflictLaw(model.law, model.fiber.columns, model.fiber.target))
        if join:
            assert any(len(scope) == 2 * join for s in model.shores for scope, _ in s.constraints)
            rejected(lambda: ComparedPrismReference(reader, pins, obs, weight=q))
        else:
            assert ComparedPrismReference(reader, pins, obs, weight=q).g == sum(counts)
            records.append((obs, query))
        weights = [s.mass(exact_count) for s in model.shores]
        assert sorted(weights) == [c for c in counts if c]
        assert three_fill_counts(model, model.fiber.logical) == counts
        assert model.fiber.logical_count * q < Fraction(1, 2**1000)
        cells = []
        for i, j in product(range(2), repeat=2):
            extended = obs + (((query[0],), i), ((query[1],), j))
            fiber = NamedParityFiber(reader.native, model.ref, extended)
            assert 2 * fiber.lift_count == model.fiber.lift_count
            cells.append(sum(three_fill_counts(model, fiber.logical)))
        assert cells == [sum(counts) - ones, ones, ones, sum(counts) - ones]
        words = []
        for index in range(len(weights)):
            words.append(complete(reader, case, pins, obs, model, SelectGroundShore(weights, index)))
        draw = complete(reader, case, pins, obs, model, Random(2318))
        if not join:
            replay.append(draw)
        print("format, flip, joined comparisons, query, shore masses, four cell counts, first pair",
              decorated, flip, join, query, weights, cells, tuple(draw[v] for v in query))
        if not flip and not join:
            both = checked_repeated_words(reader.native, reader.fibers.pinned, repeats, words)
            print("registered conditional draw on each shore", decorated, both)
    (a, qa), (b, qb) = records
    assert qa == qb and [row for row, _ in a] == [row for row, _ in b]
    assert sum(x != y for x, y in zip(a, b, strict=True)) == 1
    print("registered draws on opposite target signs", decorated,
          checked_repeated_words(reader.native, reader.fibers.pinned, repeats, replay))


def triangle_relay(base):
    """Double the interfaces of one edge in a triangle expansion of a cubic graph."""
    graph = nx.Graph()
    ports = {}
    for i in sorted(base):
        triangle = [3*i + j for j in range(3)]
        nx.add_cycle(graph, triangle)
        for j, neighbor in enumerate(sorted(base[i])):
            ports[i, neighbor] = triangle[j]
    crossing = [(ports[i, j], ports[j, i]) for i, j in sorted(base.edges())]
    graph.add_edges_from(crossing[1:])
    return graph, crossing


def graft(base, core):
    graph, crossing = triangle_relay(base)
    expanded = nx.disjoint_union(core, graph)
    expanded.remove_edge(4, 9)
    a, b = crossing[0]
    spokes = [(i, i + 5) for i in range(4)] + [(4, 10 + a), (9, 10 + b)]
    expanded.add_edges_from(spokes[-2:])
    spokes.extend((10 + i, 10 + j) for i, j in crossing[1:])
    assert nx.is_connected(expanded) and nx.is_perfect_matching(expanded, spokes)
    return expanded, dict(spokes + [(v, u) for u, v in spokes])


def growing():
    for base in [nx.complete_graph(4), torus(4), torus(6), torus(8)]:
        graphs = [graft(base, g) for g in (nx.petersen_graph(), nx.circular_ladder_graph(5))]
        size = len(graphs[0][0])
        prism = nx.circular_ladder_graph(2 * ((size + 5) // 6))
        color = nx.bipartite.color(prism)
        law = SimpleNamespace(n=len(prism), ends=list(prism.edges()))
        old = sum(color[v] << v for v in prism)
        rows = []
        flipped_row = None
        for shore, (g, mate) in enumerate(graphs):
            slots = {}
            for i in g:
                start = law.n + 12*i + (0 if color[law.ends[i][0]] ^ shore else 5)
                neighbors = sorted(set(g[i]) - {mate[i]}) + [mate[i]]
                for j, at in zip(neighbors, (5, 6, 3), strict=True):
                    slots[i, j] = start + at
            for u, v in g.edges():
                if shore or {u, v} != {2, 3}:
                    if not shore and {u, v} == {6, 9}:
                        flipped_row = len(rows)
                    rows.append((0, (1 << slots[u, v]) | (1 << slots[v, u]), 0))
        assert flipped_row is not None
        changed = rows.copy()
        changed[flipped_row] = (0, rows[flipped_row][1], 1)
        for j, side in enumerate((old, old ^ ((1 << law.n) - 1))):
            model = GeneralShore(law, side, rows)
            assert nx.is_connected(model.graph) and not nx.is_bipartite(model.graph)
            if j:
                assert "contradictory" in rejected(lambda: GeneralShore(law, side, changed))
            else:
                switched = GeneralShore(law, side, changed)
                assert nx.is_connected(switched.graph) and not nx.is_bipartite(switched.graph)
            if len(base) == 4:
                scale = 4 * 3**(len(law.ends) - size)
                assert model.mass(exact_count) == (6, 11)[j] * scale
                probe = law.n + (4 if color[law.ends[0][0]] else 9)
                one = [(0, 1 << probe, 1)]
                assert GeneralShore(law, side, rows + one).mass(exact_count) == (2, 11)[j] * scale
                if not j:
                    assert switched.mass(exact_count) == 8 * scale
                    rejected(lambda: GeneralShore(law, side, changed + one))
        print("triangle relay base, connected service rows, residual logical comparisons",
              len(base), size, len(rows))


if __name__ == "__main__":
    local_ports()
    growing()
    for layout in (False, True):
        check_received(layout)
