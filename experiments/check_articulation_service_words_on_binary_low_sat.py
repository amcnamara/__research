"""Check cubic binary-low sources joined by real service articulations, and both native lifts."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from articulation_service_words_on_binary_low_sat import block_service_word
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_binary_low_services_on_signed_sat_covers import k4_rules, literal_loss, make_rows
from check_sat_loss_at_five_row_junctions import print_native
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from matched_components_at_the_clause_cutoff import maximum_matching
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift


def fork_holes(singleton_port):
    return tuple(mask for mask in range(8) if mask.bit_count() >= 2 and mask & (1 << singleton_port))


def scope_rules(edges, holes):
    """One binary low per edge and one further high per three spare low sites."""
    lows, ports, spares = [], defaultdict(list), []
    for i, (left, right) in enumerate(edges):
        sites = tuple(range(3*i+1, 3*i+4))
        lows.append((sites, (0, 4)))
        ports[left].append(sites[0])
        ports[right].append(sites[1])
        spares.append(sites[2])
    assert set(ports) == set(holes) and all(len(group) == 3 for group in ports.values())
    assert len(spares) % 3 == 0
    highs = [(tuple(group), holes[node]) for node, group in ports.items()]
    spare_highs = [(tuple(spares[i:i+3]), (1, 2, 7)) for i in range(0, len(spares), 3)]
    return lows + highs + spare_highs


def mixed_chain(cells):
    if cells < 2 or cells % 2:
        raise ValueError("use an even number of alternating K4 cells")
    edges, holes = [], {}
    for cell in range(cells):
        fork = cell % 2 == 0
        core = k4_rules(all_forks=fork)
        for vertex in range(4):
            holes[cell, vertex] = core[6+vertex][1]
        for i, (left, right) in enumerate(combinations(range(4), 2)):
            split = (i == 0 and cell > 0) or (i == 5 and cell+1 < cells)
            if split:
                port = (cell, "left" if i == 0 else "right")
                edges.extend((((cell, left), port), (port, (cell, right))))
                # The bridge is third in the new high's port order.
                holes[port] = fork_holes(2) if fork else (0, 1, 7)
            else:
                edges.append(((cell, left), (cell, right)))
    edges.extend((((c, "right"), (c+1, "left")) for c in range(cells-1)))
    return scope_rules(edges, holes)


def boundary_rules(forced):
    edges, holes = [], {"center": fork_holes(0)}
    for arm in range(3):
        a, b, c = ((arm, name) for name in "abc")
        edges.extend((("center", a), (a, b), (a, c), (b, c), (b, c)))
        holes[a] = fork_holes(0) if arm in forced else (0, 1, 2)
        holes[b] = holes[c] = fork_holes(0)
    return scope_rules(edges, holes)


def verify_source(rows):
    entries = Counter(rows)
    assert max(entries.values()) == 1
    assert all(len({abs(v) for v in row}) == 3 for row in rows)
    assert set(Counter(abs(v) for row in rows for v in row).values()) == {5}
    model = BinaryLowSource(entries)
    active = nx.Graph()
    incidence = nx.Graph()
    for edge, ends in model.ends.items():
        active.add_edge(ends[0][0], ends[1][0])
        for high in model.highs:
            if set(edge).intersection(high):
                incidence.add_edge(edge, high)
    assert nx.is_connected(incidence) and set(dict(incidence.degree()).values()) == {3}
    assert nx.is_connected(active)
    return model, active


def sign_against_safe_matching(rows):
    source = BinaryLowSource(Counter(rows))
    choices = {}
    for low, endpoints in source.ends.items():
        choices[low] = {(high, i): port for high, port in endpoints
                        for i, slot in enumerate(source.highs[high].slots) if slot & port}
    matched, _ = maximum_matching(source.lows, choices)
    flip = set()
    for low, slot in matched.items():
        high = slot[0]
        if high in source.forks:
            port = choices[low][slot]
            flip.add(high[port.bit_length()-1])
    # Exactly the matched port, or no port, is a legal corner at every fork.
    # In the switched coordinates it is 000, the first witness for that demand.
    switched = [tuple(-v if abs(v) in flip else v for v in row) for row in rows]
    changed = BinaryLowSource(Counter(switched))
    assert all(changed.highs[h].maximal == t.maximal for h, t in source.highs.items())
    return switched


def chain_checks():
    counts = []
    for cells in (2, 4, 8, 16):
        rows = make_rows(mixed_chain(cells), seed=432+cells)
        source, graph = verify_source(rows)
        h, t = len(source.forks), len(source.ternary)
        assert h == t == 3*cells-1
        assert (1 << h) > len(source.lows)+1 and 3**t > len(source.lows)+1
        assert len(rows) == 5*(9*cells-3)
        assert len(list(nx.articulation_points(graph))) == 2*(cells-1)
        assert max(map(len, nx.biconnected_components(graph))) <= 6
        prior = source.fit()
        assert prior.failed == literal_loss(rows, prior.word)
        word = block_service_word(Counter(rows), trial_budget=1)
        assert word is not None and literal_loss(rows, word) == 0
        adversarial = sign_against_safe_matching(make_rows(mixed_chain(cells)))
        fixed = BinaryLowSource(Counter(adversarial)).fit()
        assert fixed.failed == literal_loss(adversarial, fixed.word) >= cells
        repaired = block_service_word(Counter(adversarial), trial_budget=1)
        assert repaired is not None and literal_loss(adversarial, repaired) == 0
        counts.append((cells, len(rows), h, t, prior.failed, fixed.failed, 0))
    return counts


def prior_nearest_bound():
    p = Fraction(1, 4)
    mean = sum(sum(comb(15, j)*p**j*(1-p)**(15-j) for j in range(i, 16))**2 for i in range(1, 16))
    e = Fraction(1, 2**40)
    variation = 3*e + 5*e/(1-e)
    lower = (1-e)*(mean - Fraction(15, 2)*(Fraction(1, 2**25) + Fraction(223, 225)**850)
                   - 915*variation)
    assert lower > Fraction(281332, 100000) > Fraction(45, 16)
    return float(lower)


def boundary_checks():
    outcomes = []
    raw_scopes = None
    for flags in product((0, 1), repeat=3):
        forced = {j for j, bit in enumerate(flags) if bit}
        rows = make_rows(boundary_rules(forced), seed=1541)
        model, graph = verify_source(rows)
        scopes = Counter(tuple(sorted(map(abs, row))) for row in rows)
        if raw_scopes is None:
            raw_scopes = scopes
        assert scopes == raw_scopes
        assert len(rows) == 75 and sum(len(ends) for ends in model.ends.values()) == 30
        assert len(list(nx.articulation_points(graph))) == 4
        allowed = forced <= {0} or forced <= {1, 2}
        word = block_service_word(Counter(rows), trial_budget=1)
        assert (word is not None) == allowed
        if allowed:
            assert literal_loss(rows, word) == 0
        outcomes.append((sum(1 << j for j in forced), allowed))
    return sorted(outcomes)


def native_checks():
    rows = make_rows(mixed_chain(2), seed=434)
    native, comparisons, indices = triangle_inventory(rows, 34019)
    copies = 16
    lift = SocketLift(native, copies, 2*copies, Random(19710), by_sign=True)
    original = ordinary_rows(tuple(lift.materialize()))
    rng = Random(531017)
    flips = {v for v in sorted({abs(v) for row in original for v in row}) if rng.randrange(2)}
    switched = [tuple(-v if abs(v) in flips else v for v in row) for row in original]
    reports = []
    for decorated in (False, True):
        _, _, groups = print_native(switched, decorated)
        printed = [tuple(reversed(row)) for group in groups for row in group]
        del groups
        rng.shuffle(printed)
        fit = numbered_triangle_services(printed, block_service_word)
        assert fit is not None and len(fit.clauses) == len(rows)
        assert fit.old_loss == fit.shared_cost == 0
        assert tuple(literal_loss(printed, w) for w in fit.words) == fit.costs == (0, 0)
        assert set(fit.words[0]) == set(fit.words[1]) == {abs(v) for row in printed for v in row}
        reports.append((len(printed), len(fit.words[0]), fit.length, fit.costs))
    return len(rows), comparisons, indices, reports



def wide_blocks(side):
    """Two subdivided cubic toroidal grids joined by one bridge."""
    graph = nx.Graph()
    for bank in (0, 1):
        for x, y in product(range(side), repeat=2):
            ports = [(bank, x, y, j) for j in range(4)]
            nx.add_cycle(graph, ports)
            graph.add_edge(ports[1], (bank, (x+1) % side, y, 3))
            graph.add_edge(ports[0], (bank, x, (y+1) % side, 2))
        first, second = (bank, 0, 0, 0), (bank, 0, 0, 1)
        bridge_end = (bank, -1, 0, 0)
        graph.remove_edge(first, second)
        graph.add_edges_from(((first, bridge_end), (bridge_end, second)))
    graph.add_edge((0, -1, 0, 0), (1, -1, 0, 0))
    edges = list(graph.edges)
    augmented = graph.copy()
    augmented.add_edges_from(("auxiliary", v) for v in graph)
    orientation = set(nx.eulerian_circuit(augmented))
    inbound = defaultdict(list)
    for a, b in edges:
        inbound[a].append((b, a) in orientation)
        inbound[b].append((a, b) in orientation)
    holes = {}
    for v, bits in inbound.items():
        assert sum(bits) in (1, 2)
        singleton = bits.index(sum(bits) == 1)
        holes[v] = fork_holes(singleton) if v[0] == 0 else (0, 1, 7)
    rows = make_rows(scope_rules(edges, holes), seed=39000+side)
    model = BinaryLowSource(Counter(rows))
    assert len(model.forks) == len(model.ternary) == 4*side**2+1
    word = block_service_word(Counter(rows), trial_budget=1)
    assert word is not None and literal_loss(rows, word) == 0
    return side, len(rows), len(model.forks), len(model.ternary), 0


if __name__ == "__main__":
    print("Toroidal blocks", [wide_blocks(side) for side in (3,5,8)], flush=True)
    print("Mixed K4 chains (cells, old clauses, forks, three modes, random-sign prior, switched prior, block losses)", chain_checks(), flush=True)
    print("Original-strength nearest-label lower price per pivot at repetition 1700", prior_nearest_bound())
    print("Boundary demands on identical 75-clause scope lists", boundary_checks(), flush=True)
    print("Switched supported triangles on two complete native layouts", native_checks(), flush=True)
