"""Verify planar old primals, quartet cut prices and full words on both native printers."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random

import networkx as nx

from check_cut_orientations_and_full_numbered_folded_sat_words import literal_loss
from check_received_quartet_partitions_on_branching_sat_cores import price_complete_connector
from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import numbered_rows
from connected_piece_fits_on_branching_numbered_sat_quotients import numbered_tree_words
from planar_old_primals_for_received_folded_sat import grid_and_cubes, retained_frames, root_cube_edges


def clause_graph(source):
    g = nx.Graph()
    for row in source.clauses:
        g.add_edges_from(combinations(map(abs, row), 2))
    return g


def line_graph_model(source):
    """Orient one cycle and a forest flowing to it; assign all other edges a tail."""
    graph = source.graph
    cycle = [source.first_cube + i for i in (0, 1, 3, 2)]
    tail = {tuple(sorted((v, w))): v for v, w in zip(cycle, cycle[1:]+cycle[:1])}
    reached = set(cycle)
    queue = deque(cycle)
    while queue:
        v = queue.popleft()
        for w in graph[v]:
            if w not in reached:
                tail[tuple(sorted((v, w)))] = w
                reached.add(w)
                queue.append(w)
    parts = defaultdict(set)
    edges = sorted(tuple(sorted(edge)) for edge in graph.edges)
    for name, edge in enumerate(edges, 1):
        parts[tail.get(edge, edge[0])].add(name)
    return parts


def verify_geometry():
    history = []
    for side, height in ((2, 0), (3, 1), (4, 3), (6, 4), (8, 5)):
        source = grid_and_cubes(side, height, 419)
        g = source.graph
        old = clause_graph(source)
        assert nx.is_connected(g) and nx.is_bipartite(g) and set(dict(g.degree).values()) == {3}
        assert all(source.color[u] != source.color[v] for u, v in g.edges)
        assert nx.check_planarity(old)[0]
        assert set(dict(old.degree).values()) == {4}
        assert set(Counter(abs(v) for row in source.clauses for v in row).values()) == {5}
        assert len(set(source.clauses)) == len(source.clauses)
        # Each corner-zero signed chart is true at every literal of the planted word.
        witness = {abs(v): int(v > 0) for row in source.charts.values() for v in row}
        assert literal_loss(source.clauses, witness) == 0
        parts = line_graph_model(source)
        assert all(parts[v] and nx.is_connected(old.subgraph(parts[v])) for v in g)
        assert sum(len(p) for p in parts.values()) == len(old) == len(set.union(*parts.values()))
        assert all(any(old.has_edge(i, j) for i in parts[v] for j in parts[w]) for v, w in g.edges)
        grid = [set.union(*(parts[v] for v in fiber)) for fiber in source.grid_fibers]
        assert all(nx.is_connected(old.subgraph(p)) for p in grid)
        assert sum(map(len, grid)) == len(set.union(*grid))
        for i in range(side*side):
            neighbors = ([i+1] if i % side < side-1 else []) + ([i+side] if i < side*(side-1) else [])
            assert all(any(old.has_edge(v, w) for v in grid[i] for w in grid[j]) for j in neighbors)

        root = min(parts[source.first_cube])
        depths = nx.single_source_shortest_path_length(old, root, cutoff=12*height+14)
        cells = 2**(height+1)-1
        assert all(parts[source.first_cube+8*j] & depths.keys() for j in range(cells))
        history.append((side, height, len(old), len(source.clauses), cells, len(depths)))
    return history


def refine(graph, parts, period, residue):
    result = []
    for part in parts:
        sub = graph.subgraph(part)
        depths = nx.single_source_shortest_path_length(sub, min(part))
        if max(depths.values()) < period:
            result.append(part)
            continue
        bands = defaultdict(set)
        for v, depth in depths.items():
            bands[(depth+residue)//period].add(v)
        for band in bands.values():
            result.extend(frozenset(c) for c in nx.connected_components(graph.subgraph(band)))
    return tuple(result)


def separation_test():
    source = grid_and_cubes(3, 2, 451)
    g = clause_graph(source)
    legs = defaultdict(set)
    for clause in source.clauses:
        rep = min(map(abs, clause))
        for v in map(abs, clause):
            legs[v].add(rep)
    cases = []
    for period in (4, 6):
        hist = Counter({(frozenset(g),): 1})
        for _ in range(3):
            new = Counter()
            for parts, count in hist.items():
                for residue in range(period):
                    tiles = tuple(sorted(refine(g, parts, period, residue), key=min))
                    new[tiles] += count
            hist = new
        assert sum(hist.values()) == period**3
        cut = Counter()
        separated = Counter()
        distances = dict(nx.all_pairs_shortest_path_length(g))
        for parts, count in hist.items():
            owner = {v: i for i, part in enumerate(parts) for v in part}
            assert len(owner) == len(g)
            assert all(distances[v][w] <= 36*period for part in parts for v in part for w in part)
            for x, y in g.edges:
                if owner[x] != owner[y]:
                    cut[tuple(sorted((x, y)))] += count
            for x, reps in legs.items():
                if len({owner[v] for v in reps}) > 1:
                    separated[x] += count
        assert 0 < max(cut.values()) <= 3*period**2
        for x, reps in legs.items():
            price = sum(cut[tuple(sorted((x, r)))] for r in reps if r != x)
            assert separated[x] <= price
        cases.append((period, len(hist), len(g.edges)*period**3, max(cut.values()),
                      max(separated.values())))
    return cases


def measured_grids():
    history = []
    for side, height in ((2, 1), (4, 3), (8, 5)):
        source = grid_and_cubes(side, height, 831)
        edges = sorted(source.graph.edges)
        inventory = retained_frames(source, edges, 9821, heavy=1, opposed=False)
        observed = nx.Graph()
        layers = {}
        for edge, (frame, _) in zip(edges, inventory[::2], strict=True):
            left, right = sorted(edge, key=source.color.__getitem__)
            for vertex, offset in ((left, 0), (right, 30)):
                endpoints = abs(frame[offset]), abs(frame[offset+2])
                assert layers.setdefault(vertex, endpoints) == endpoints
            for j, k in product((0, 1), repeat=2):
                quartet = frame[2*j:2*j+2] + frame[30+2*k:32+2*k]
                assert len(set(map(abs, quartet))) == 4
                observed.add_edge(abs(quartet[0]), abs(quartet[2]))
        assert nx.is_biconnected(observed) and len(observed) == 2*len(source.graph)
        assert all(observed.has_edge(layers[a][0], layers[b][0]) for a, b in edges)
        grid = [{layers[v][0] for v in part} for part in source.grid_fibers]
        assert all(nx.is_connected(observed.subgraph(part)) for part in grid)
        for i, part in enumerate(grid):
            neighbors = ([i+1] if i % side < side-1 else []) + ([i+side] if i < side*(side-1) else [])
            assert all(any(observed.has_edge(v, w) for v in part for w in grid[j]) for j in neighbors)
        root = layers[source.first_cube][0]
        ball = nx.single_source_shortest_path_length(observed, root, cutoff=6*height+7)
        assert all(layers[source.first_cube+8*i][0] in ball for i in range(2**(height+1)-1))
        history.append((side, height, len(observed), 4*len(edges), len(ball)))
    return history


def received_words():
    source = grid_and_cubes(4, 3, 419)
    inventory = retained_frames(source, root_cube_edges(source), 6213)
    rows = numbered_rows(inventory, 2)
    pivots = len(rows)//30
    observations = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [clause[::-1] for block in blocks for clause in block]
        Random(4917).shuffle(printed)
        length, fit, outputs = numbered_tree_words(printed)
        assert fit is not None and length is not None
        costs = tuple(literal_loss(printed, word) for word, _ in outputs)
        assert costs == tuple(cost for _, cost in outputs)
        assert 32*max(costs) < 3*len(rows)
        observations.append((len(printed), pivots, length, len(fit.pieces), fit.cut_weight,
                             fit.orientation.loss, costs))
    assert observations[0][1:] == observations[1][1:]
    prices, costs = price_complete_connector(inventory)
    assert costs[0] == costs[1] and costs[2] == costs[3]
    assert 32*max(costs) < 90*prices[0]
    return observations, (prices, costs)


if __name__ == "__main__":
    print("old grid minor, branching ball, exact degree and native model", verify_geometry(), flush=True)
    print("unit-edge separation and clause-center leg charges", separation_test(), flush=True)
    print("actual connected bank quartets carrying the grid and branching ball", measured_grids(), flush=True)
    print("clause-only finished words and full 31-by-31 omission prices", received_words(), flush=True)
