"""Exhaust literal selections through six ports and price the auxiliary clauses of cyclic components."""

from itertools import combinations, product

import networkx as nx

from check_matching_deficiency_of_physical_conflict_trees import subset_deficiency
from ordinary_sat_from_five_neighbor_conflict_components import PhysicalCNF, component_literals


def check_local(graph):
    labels, side, last = component_literals(graph, 0, allow_residual=True)
    realized = set()
    for values in product((0, 1), repeat=last):
        def truth(lit):
            return values[abs(lit)-1] ^ (lit < 0)
        if not all(any(truth(lit) for lit in row) for row in side):
            continue
        mask = sum(1 << i for i, lit in labels.items() if truth(lit))
        realized.add(mask)
    possible = set(realized)
    for i in graph:
        possible.update(mask ^ (1 << i) for mask in tuple(possible) if mask >> i & 1)
    actual = {mask for mask in range(1 << len(graph)) if all(not (mask >> i & mask >> j & 1) for i, j in graph.edges)}
    assert possible == actual
    return len(side)-last+1


def six_ports():
    checked = non_trees = dominoes = subsets = 0
    for left in (1, 2, 3):
        edges = tuple(product(range(left), range(left, 6)))
        for mask in range(1 << len(edges)):
            graph = nx.Graph()
            graph.add_nodes_from(range(6))
            graph.add_edges_from(e for j, e in enumerate(edges) if mask >> j & 1)
            if not nx.is_connected(graph):
                continue
            rank = check_local(graph)
            assert rank in (0, 1)
            if rank:
                assert sorted(dict(graph.degree()).values()) in ([2]*6, [2]*4+[3]*2)
                dominoes += graph.number_of_edges() == 7
                non_trees += 1
            checked += 1
            subsets += 1 << len(graph)
    # A cube has a nontrivial residual surplus even when no cell needs a cubic vertex.
    cube = nx.convert_node_labels_to_integers(nx.cubical_graph())
    assert check_local(cube) == 5
    return checked, subsets, non_trees, dominoes


def measured_chart(graph, private):
    labels, side, last = component_literals(graph, 0, allow_residual=True)
    scopes = {i: [0] for i in graph}
    named = {i: {0: labels[i]} for i in graph}
    components = [(0, frozenset(graph), side)]
    for i in private:
        part = len(components)
        last += 1
        scopes[i].append(part)
        named[i][part] = last
        components.append((part, frozenset([i]), ()))
    clauses = tuple(tuple(row.values()) for row in named.values())
    return PhysicalCNF(scopes, named, {}, clauses, side, tuple(components), {})


def subset_prices():
    cycle = nx.cycle_graph(6)
    domino = nx.Graph([(0, 3), (0, 4), (0, 5), (1, 3), (2, 3), (1, 4), (2, 5)])
    total = 0
    for graph in (cycle, domino):
        for size in range(7):
            for private in combinations(range(6), size):
                chart = measured_chart(graph, private)
                ordinary = [tuple(map(abs, row)) for row in chart.primary+chart.side]
                assert chart.deficits() == (6-size, 6-size)
                assert subset_deficiency(ordinary) == 6-size
                total += 1 << len(ordinary)
    cube = nx.convert_node_labels_to_integers(nx.cubical_graph())
    for size in range(9):
        chart = measured_chart(cube, range(size))
        assert chart.deficits() == (12-size, 12-size)
    return total


if __name__ == "__main__":
    print("connected bipartite six-port graphs, word subsets, non-trees, dominoes:", six_ports(), flush=True)
    print("indexed ordinary row subsets compared to the cyclic deficit:", subset_prices(), flush=True)
