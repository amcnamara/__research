"""Legal missing-edge completions and their named witnesses on a half-clique host."""

import networkx as nx


def normalized(edges):
    return frozenset(tuple(sorted(edge)) for edge in edges)


def cubic_instance(graph):
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or not graph or any(degree != 3 for _, degree in graph.degree())):
        raise ValueError("expected a nonempty simple cubic graph")
    source = nx.convert_node_labels_to_integers(graph, ordering="sorted")
    matching = normalized(nx.max_weight_matching(source, maxcardinality=True, weight=None))
    if 2 * len(matching) != len(source):
        # A three-edge-colorable graph has a perfect matching of each color.
        source = nx.petersen_graph()
        matching = normalized((i, i + 5) for i in range(5))
    factor = normalized(source.edges) - matching
    return source, factor


def factor_cycles(n, edges):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        if not 0 <= a < b < n:
            raise ValueError("expected normalized simple edges")
        neighbors[a].add(b)
        neighbors[b].add(a)
    if any(len(row) != 2 for row in neighbors):
        raise ValueError("not a spanning two-factor")
    seen = set()
    cycles = []
    for start in range(n):
        if start in seen:
            continue
        ring = [start]
        previous, current = start, min(neighbors[start])
        while current != start:
            ring.append(current)
            following, = neighbors[current] - {previous}
            previous, current = current, following
        seen.update(ring)
        cycles.append(tuple(ring))
    return cycles


def color_from_half_set(graph, factor, chosen):
    edges = normalized(graph.edges)
    chosen = set(chosen)
    if len(chosen) * 2 != len(graph) or not chosen <= set(graph) or not factor <= edges:
        raise ValueError("expected a half set and a permitted factor")
    colors = dict.fromkeys(edges - factor, 2)
    for ring in factor_cycles(len(graph), factor):
        for a, b in zip(ring, ring[1:] + ring[:1], strict=True):
            if (a in chosen) == (b in chosen):
                raise ValueError("half set fails on an edge")
            colors[tuple(sorted((a, b)))] = int(a not in chosen)
    if any({colors[tuple(sorted((v, w)))] for w in graph[v]} != {0, 1, 2} for v in graph):
        raise ValueError("incomplete cubic coloring")
    return colors


def half_set_from_color(graph, colors):
    if set(colors) != normalized(graph.edges):
        raise ValueError("incomplete edge assignment")
    if any({colors[tuple(sorted((v, w)))] for w in graph[v]} != {0, 1, 2} for v in graph):
        raise ValueError("improper edge assignment")
    factor = frozenset(e for e, color in colors.items() if color != 2)
    chosen = set()
    for ring in factor_cycles(len(graph), factor):
        for a, b in zip(ring, ring[1:] + ring[:1], strict=True):
            if colors[tuple(sorted((a, b)))] == 0:
                chosen.add(a)
    return factor, chosen
