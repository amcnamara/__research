"""Six ordinary coloring tests for a four-edge cut, with constructive expansion.

The executable takes a simple cubic graph on integer names. It recognizes small
pieces by short cycles and solves components with at most two odd sites.
For larger odd sets see the disjoint-paths reduction in the accompanying note.
"""

from collections import defaultdict

import networkx as nx


def edge(x, y):
    return (x, y) if x < y else (y, x)


def closed_coloring(edges):
    """One ordinary multigraph coloring, for bounded-size closures only."""
    incident = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        if u == v:
            return None
        incident[u].append(i)
        incident[v].append(i)
    assert all(len(row) == 3 for row in incident.values())
    neighbors = [set(incident[u] + incident[v]) - {i}
                 for i, (u, v) in enumerate(edges)]
    values = {}

    def visit():
        if len(values) == len(edges):
            return values.copy()
        remaining = {i: {1, 2, 3} - {values.get(j) for j in row}
                     for i, row in enumerate(neighbors) if i not in values}
        i = min(remaining, key=lambda j: len(remaining[j]))
        for color in sorted(remaining[i]):
            values[i] = color
            result = visit()
            if result is not None:
                return result
            del values[i]
        return None

    result = visit()
    return None if result is None else [result[i] for i in range(len(edges))]


def caps(interior, ports):
    """Return the six decisions, retaining only one found coloring per YES."""
    rows = list(interior.edges)
    a = max(interior) + 1
    b = a + 1
    tests = {}
    for mate in (1, 2, 3):
        i, j = sorted({1, 2, 3} - {mate})
        p = (0, mate, i, j)
        w, x, y, z = (ports[t] for t in p)
        for same, extra in [(True, [(w, x), (y, z)]),
                            (False, [(w, a), (x, a), (y, b), (z, b), (a, b)])]:
            colors = closed_coloring(rows + extra)
            if colors is None:
                tests[mate, same] = None
                continue
            tail = colors[len(rows):]
            if same:
                tail = (tail[0], tail[0], tail[1], tail[1])
            order = dict(zip(p, tail[:4], strict=True))
            tests[mate, same] = (tuple(order[t] for t in range(4)),
                                 {edge(*e): c for e, c in zip(rows, colors)})
    return tests


def pattern(word):
    return tuple(i for i, c in enumerate(word) if c == word[0])


def short_parts(graph):
    """Only edges on cycles of length at most five join sites into one part."""
    if graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph):
        raise ValueError("need a simple undirected graph")
    if not graph or any(deg != 3 for _, deg in graph.degree):
        raise ValueError("need a cubic graph")
    short = nx.Graph()
    short.add_nodes_from(graph)
    for a, b in graph.edges:
        other = nx.restricted_view(graph, [], [(a, b)])
        if b in nx.single_source_shortest_path_length(other, a, cutoff=4):
            short.add_edge(a, b)
    return list(nx.connected_components(short))


def kernel_flow(wires):
    """On each component with two odd vertices use two disjoint paths."""
    adj = nx.Graph()
    for e, (a, b) in wires.items():
        if a == b:
            continue  # Both incidences cancel. Leave the loop at color 3.
        # Subdivision distinguishes parallel edges. Original edges have tuple IDs.
        adj.add_edges_from([(a, ("wire", e)), (("wire", e), b)])
    colors = dict.fromkeys(wires, 3)
    for part in nx.connected_components(adj):
        odd = [v for v in part if adj.degree(v) % 2]
        if not odd:
            continue
        if len(odd) != 2:
            raise ValueError("more than two odd vertices, general linkage required")
        paths = list(nx.edge_disjoint_paths(adj, *odd, cutoff=2))
        if len(paths) < 2:
            return None
        for bit, path in zip((1, 2), paths, strict=True):
            for _, e in path[1::2]:
                colors[e] ^= bit
    return colors


def change_type(wires, colors, node, boundary):
    """Switch between two of the four legs, leaving exterior conservation intact."""
    pair = set(colors[e] for e in boundary)
    if len(pair) == 1:
        pair.add(min({1, 2, 3} - pair))
    a, b = pair
    paths = nx.Graph()
    for e, ends in wires.items():
        if colors[e] in pair:
            u, v = (("leaf", e) if x == node else x for x in ends)
            paths.add_edge(u, v, wire=e)
    # Parallel wires may be coalesced here, since we need just one simple path.
    trace = nx.single_source_shortest_path(paths, ("leaf", boundary[0]))
    target = next(("leaf", e) for e in boundary[1:] if ("leaf", e) in trace)
    path = trace[target]
    for u, v in zip(path, path[1:]):
        colors[paths[u][v]["wire"]] ^= a ^ b


def solve(graph, *, stats=None, kernel=kernel_flow):
    """Return a coloring or None for NO. An alternative kernel must give exact
    flow decisions and witnesses on its domain and raise ValueError elsewhere.
    """
    blocks = short_parts(graph)
    owner = {v: i for i, block in enumerate(blocks) for v in block}
    wires = {edge(u, v): [min(u, v), max(u, v)]
             for u, v in graph.edges if owner[u] != owner[v]}
    pieces = []
    for i, block in enumerate(blocks):
        exits = sorted((u, edge(u, v)) for u in block for v in graph[u] if v not in block)
        if len(exits) != 4 or len(block) > 18:
            raise ValueError("not a bounded four-terminal piece")
        ports, boundary = zip(*exits)
        tests = caps(graph.subgraph(block).copy(), ports)
        denied = [k for k, t in tests.items() if t is None]
        if len(denied) == 6:
            return None
        side = [0] * 4
        middle = None
        if denied:
            (mate, same), = denied
            side = [int(j not in (0, mate)) for j in range(4)]
            if same:  # Failed equality closure forces the complementary inequality.
                middle = ("central", i)
                wires[middle] = [(i, 0), (i, 1)]
        for u, e, j in zip(ports, boundary, side, strict=True):
            wires[e][wires[e].index(u)] = (i, j)
        pieces.append((i, ports, boundary, side, middle, tests, not denied))
    colors = kernel(wires)
    if colors is None:
        return None
    switches = 0
    for i, ports, boundary, side, middle, tests, free in pieces:
        def values():
            return tuple(colors[e] for e in boundary)

        by_type = {pattern(t[0]): t for t in tests.values() if t is not None}
        if pattern(values()) not in by_type:
            assert free and len(by_type) >= 3
            change_type(wires, colors, (i, 0), boundary)
            switches += 1
        given, inside = by_type[pattern(values())]
        rename = dict(zip(given, values(), strict=True))
        for old, new in zip(sorted({1, 2, 3} - set(given)),
                            sorted({1, 2, 3} - set(values())), strict=True):
            rename[old] = new
        assert tuple(rename[c] for c in given) == values()
        if middle is not None:
            del wires[middle], colors[middle]
        for u, e, j in zip(ports, boundary, side, strict=True):
            wires[e][wires[e].index((i, j))] = u
        for e, c in inside.items():
            wires[e] = list(e)
            colors[e] = rename[c]
    assert len(colors) == graph.number_of_edges()
    assert all({colors[edge(u, v)] for v in graph[u]} == {1, 2, 3} for u in graph)
    if stats is not None:
        stats.update(parts=len(pieces), switches=switches)
    return colors
