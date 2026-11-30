"""Independently check separator prices, pinned low edges and both literal SAT encodings."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from articulation_service_words_on_binary_low_sat import block_service_word, service_slots
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_articulation_service_words_on_binary_low_sat import fork_holes, scope_rules, sign_against_safe_matching
from check_binary_low_services_on_signed_sat_covers import literal_loss, make_rows
from separating_mixed_services_on_numbered_sat import (
    mask_capacities, minimum_service_separator, separated_service_word, solve_with_pins,
)


def joined_grids(side):
    """Two pairs of cycles with horizontal and vertical orders, joined by four independent edges."""
    coords = list(product(range(side), repeat=2))
    cut = set(coords[:2])
    graph = nx.Graph()
    for bank in (0, 1):
        for layer, order in enumerate((coords, sorted(coords, key=lambda p: p[::-1]))):
            nx.add_cycle(graph, [(bank, layer, i, j) for i, j in order])
        graph.add_edges_from(((bank, 0, i, j), (bank, 1, i, j)) for i, j in coords if (i, j) not in cut)
    graph.add_edges_from(((0, layer, i, j), (1, layer, i, j)) for i, j in sorted(cut) for layer in (0, 1))
    assert set(dict(graph.degree()).values()) == {3} and nx.is_biconnected(graph)
    edges = list(graph.edges)
    # Every high can serve the one or two incoming edges of a balanced orientation.
    augmented = graph.copy()
    augmented.add_edges_from(("auxiliary", v) for v in graph)
    oriented = set(nx.eulerian_circuit(augmented))
    incoming = defaultdict(list)
    for a, b in edges:
        incoming[a].append((b, a) in oriented)
        incoming[b].append((a, b) in oriented)
    holes = {}
    for v, bits in incoming.items():
        assert sum(bits) in (1, 2)
        holes[v] = fork_holes(bits.index(sum(bits) == 1)) if v[0] == 0 else (0, 1, 7)
    return sign_against_safe_matching(make_rows(scope_rules(edges, holes)))


def service_graph(ends, options):
    graph = nx.Graph()
    graph.add_nodes_from(options)
    graph.add_edges_from((a, b) for (a, _), (b, _) in ends.values())
    return graph


def brute_cuts(ends, options):
    graph = service_graph(ends, options)
    names = list(options)
    best_size, best_price = len(names), 3**len(names)
    for size in range(1 + len(names)):
        for removed in combinations(names, size):
            nodes = set(names).difference(removed)
            for group in nx.connected_components(graph.subgraph(nodes)):
                if any(service_slots(options[h]) is None for h in group) and any(len(options[h]) == 3 for h in group):
                    break
            else:
                best_size = min(best_size, size)
                best_price = min(best_price, prod(len(options[h]) for h in removed))
    return best_size, best_price


def local_checks():
    rand = Random(328301)
    catalogs = ((3, 4), (3, 5, 6), (1, 2), (1,), (3, 5))
    prices = pinned = comparisons = 0
    for n in range(1, 33):
        weights = mask_capacities(n)
        pairs = sorted((2**a * 3**b, a * weights[2] + b * weights[3])
                       for a in range(n+1) for b in range(n+1-a))
        assert all(i < j and x < y for (i, x), (j, y) in zip(pairs, pairs[1:]))
        prices += len(pairs) - 1
    for n in range(2, 8):
        for trial in range(12):
            options = {v: rand.choice(catalogs) for v in range(n)}
            ports = {v: [1, 2, 4] for v in options}
            ends = {}
            for a, b in rand.sample(list(combinations(options, 2)), n*(n-1)//2):
                if ports[a] and ports[b] and rand.randrange(3):
                    ends[a, b] = ((a, ports[a].pop()), (b, ports[b].pop()))
            best_size, best_price = brute_cuts(ends, options)
            unit = minimum_service_separator(ends, options, unit=True)
            cut = minimum_service_separator(ends, options)
            assert len(unit) == best_size and prod(len(options[h]) for h in cut) == best_price
            for chosen in product(*(options[h] for h in cut)):
                fixed = dict(zip(cut, chosen, strict=True))
                result = solve_with_pins(ends, options, fixed)
                oracle = False
                for assignment in product(*(options[h] if h not in fixed else (fixed[h],) for h in options)):
                    legal = all(any(assignment[h] & port for h, port in row) for row in ends.values())
                    comparisons += 1
                    oracle |= legal
                assert (result is not None) == oracle
                if result is not None:
                    assert all(result[h] in options[h] for h in options)
                    assert all(result[h] == value for h, value in fixed.items())
                    assert all(any(result[h] & port for h, port in row) for row in ends.values())
                pinned += 1
    # Complete the three unused fork ports at a neutral high, giving a literal cubic K3,3.
    incidences = list(product(range(3), range(3, 6)))
    holes = {v: fork_holes(0) if v < 3 else (0, 1, 7) for v in range(6)}
    holes[5] = (0, 1, 2)
    rows = make_rows(scope_rules(incidences, holes))
    model = BinaryLowSource(Counter(rows))
    opt = {h: table.maximal for h, table in model.highs.items()}
    unit = minimum_service_separator(model.ends, opt, unit=True)
    weighted = minimum_service_separator(model.ends, opt)
    assert set(unit) == set(model.ternary) and len(unit) == 2
    # Zero-price, already fixed vertices can also occur in a minimum network cut.
    assert {h for h in weighted if len(opt[h]) > 1} == set(model.forks) and len(model.forks) == 3
    assert prod(len(opt[h]) for h in weighted) == 8
    assert len(rows) == 45 and literal_loss(rows, separated_service_word(rows)) == 0
    return prices, pinned, comparisons


def grid_checks():
    results = []
    for side in (2, 3, 5, 8):
        rows = joined_grids(side)
        model = BinaryLowSource(Counter(rows))
        options = {h: table.maximal for h, table in model.highs.items() if table.maximal != (0,)}
        cut = minimum_service_separator(model.ends, options)
        unit = minimum_service_separator(model.ends, options, unit=True)
        assert nx.is_biconnected(service_graph(model.ends, options)) and len(unit) == 4
        assert len(model.forks) == len(model.ternary) == 2*side**2
        assert len(cut) == 4 and all(h in model.forks for h in cut)
        internal = {low: ends for low, ends in model.ends.items() if all(h in cut for h, _ in ends)}
        assert internal
        for low, ends in internal.items():
            bad = {h: next(mask for mask in options[h] if not mask & port) for h, port in ends}
            assert solve_with_pins({low: ends}, {h: options[h] for h in bad}, bad) is None
        try:
            block_service_word(Counter(rows))
        except ValueError as error:
            assert "both block enumeration costs" in str(error)
        else:
            raise AssertionError("the earlier block test must exhaust its public budget")
        prior = model.fit()
        word = separated_service_word(rows)
        assert word is not None and literal_loss(rows, word) == 0
        assert prior.failed == literal_loss(rows, prior.word) >= side**2 - 2
        results.append((side, len(rows), len(model.forks), len(cut), len(internal), prior.failed, 0))
    return results


if __name__ == "__main__":
    print("Exact product orders, separator assignments and exhaustive mode assignments", local_checks(), flush=True)
    print("Biconnected grids (side, old rows, forks, separator, internal lows, earlier loss, new loss)",
          grid_checks(), flush=True)
