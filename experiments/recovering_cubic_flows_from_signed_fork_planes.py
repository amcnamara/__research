"""Read two binary flow coordinates from signed rank-two holes and return their native word."""

from collections import Counter, defaultdict, deque
from itertools import combinations

import networkx as nx

from affine_tables_after_signed_fork_cycles import extend_fork_assignment, lift_fork_bits, received_fork_pair
from css_regular_recognition import linear_solve
from minimum_normal_coordinates_on_signed_fork_rings import dependent_fork_numbered_pair, read_domains
from pair_projections_of_matchings_on_signed_horn_requests import matching_queries


def cubic_block_graph(triangles):
    """Recover a cubic graph from its distinct labelled vertex stars."""
    endpoints = defaultdict(list)
    for vertex, triangle in enumerate(triangles):
        for ray in triangle:
            endpoints[ray].append(vertex)
    graph = nx.Graph()
    for ray, ends in endpoints.items():
        if len(ends) != 2 or graph.has_edge(*ends):
            raise ValueError("a block does not expose two distinct endpoints per edge class")
        graph.add_edge(*ends, name=ray)
    return graph


def colors_of_block(triangles):
    """Color the observed edge classes of a cubic bipartite block or a single triangle."""
    if len(triangles) == 1:
        return dict(zip(triangles[0], (1, 2, 3), strict=True))
    graph = cubic_block_graph(triangles)
    endpoints = {name: (a, b) for a, b, name in graph.edges.data("name")}
    if not nx.is_bipartite(graph):
        raise ValueError("the recovered cubic block is not bipartite")
    colors = {}
    for color in (1, 2, 3):
        matching = matching_queries(graph)({})
        if matching is None:
            raise ArithmeticError("the recovered regular bipartite block has no perfect matching")
        for ray in matching:
            graph.remove_edge(*endpoints[ray])
            colors[ray] = color
    return colors


def color_observed_sheet(shadow, triangles, color_block=colors_of_block):
    """Glue independently colored blocks at the observable separating edge classes."""
    edge_owner = {}
    blocks = []
    for edges in nx.biconnected_component_edges(shadow):
        for a, b in edges:
            edge_owner[tuple(sorted((a, b)))] = len(blocks)
        blocks.append([])
    for triangle in triangles:
        blocks[edge_owner[triangle[:2]]].append(triangle)
    local = [color_block(part) for part in blocks]
    touching = defaultdict(list)
    for index, colors in enumerate(local):
        for ray in colors:
            touching[ray].append(index)

    result = {}
    pending = deque([(0, None)])
    visited = {0}
    while pending:
        index, common = pending.popleft()
        block_colors = local[index]
        permutation = [0, 1, 2, 3]
        if common is not None:
            a, b = block_colors[common], result[common]
            permutation[a], permutation[b] = b, a
        for ray, color in block_colors.items():
            value = permutation[color]
            if result.setdefault(ray, value) != value:
                raise ArithmeticError("two colored blocks disagree at a separating edge class")
            for other in touching[ray]:
                if other not in visited:
                    visited.add(other)
                    pending.append((other, ray))
    if len(visited) != len(blocks):
        raise ArithmeticError("a connected sheet left an uncolored block")
    return result, [len(part) for part in blocks]


def received_flow_solution(equations, holes, record=None):
    """Detect the paired sheets and their offsets directly in the observed linear forms."""
    planes = sorted({tuple(sorted(hole)) for hole in holes})
    if not planes:
        raise ValueError("the signed program has no binary planes")
    marks = {}
    for hole in holes:
        for v, bit in hole.items():
            if marks.setdefault(v, bit) != bit:
                raise ValueError("two marked corners disagree on a common direction")
    shift = linear_solve([*equations, *marks.items()])
    if shift is None:
        raise ValueError("the marked corners have no simultaneous signed origin")

    degree = Counter(v for plane in planes for v in plane)
    pairs = {}
    triangles = set()
    for plane in planes:
        private = [v for v in plane if degree[v] == 1]
        if not private:
            triangles.add(plane)
            continue
        if len(private) != 1:
            raise ValueError("an edge plane needs one private sum and two observed sheet directions")
        a, b = (v for v in plane if v != private[0])
        if a in pairs or b in pairs:
            raise ValueError("two diagonal planes use the same sheet direction")
        pairs[a], pairs[b] = b, a

    shadow = nx.Graph()
    for triangle in sorted(triangles):
        shadow.add_edges_from(combinations(triangle, 2))
    if not pairs or set(pairs) != set(shadow):
        raise ValueError("the diagonal pairs must cover exactly the two visible sheets")
    if any(tuple(sorted(pairs[v] for v in triangle)) not in triangles for triangle in triangles):
        raise ValueError("the diagonal pairs do not preserve the observed vertex triples")

    components = sorted(nx.connected_components(shadow), key=min)
    component = {v: i for i, sites in enumerate(components) for v in sites}
    assigned = {}
    block_sizes = []
    for i, sites in enumerate(components):
        others = {component[pairs[v]] for v in sites}
        if len(others) != 1 or i in others:
            raise ValueError("a sheet does not have a distinct partner")
        if next(iter(others)) < i:
            continue
        local = sorted(p for p in triangles if p[0] in sites)
        colors, sizes = color_observed_sheet(shadow.subgraph(sites), local)
        block_sizes.extend(sizes)
        for ray, color in colors.items():
            assigned[ray] = marks[ray] ^ (color & 1)
            other = pairs[ray]
            assigned[other] = marks[other] ^ (color >> 1)

    solution = linear_solve([*equations, *assigned.items()])
    if solution is None:
        raise ValueError("the constructed colors do not meet all observed affine equations")
    if any(all(((ray & solution).bit_count() & 1) == bit for ray, bit in h.items()) for h in holes):
        raise ArithmeticError("a colored sheet meets a forbidden marked corner")
    if record is not None:
        record.update(classes=len(pairs)//2, sheets=len(components),
                      blocks=tuple(sorted(block_sizes)), marked_ones=sum(marks.values()))
    return solution


def flow_fork_assignment(formula, record=None):
    raw = read_domains(formula)
    if raw is None:
        return None
    names, pure, equations, holes = raw
    answer = received_flow_solution(equations, holes, record)
    return lift_fork_bits(formula, names, pure, answer)


def flow_fork_word(counts, record=None):
    return extend_fork_assignment(counts, lambda formula: flow_fork_assignment(formula, record))


def flow_fork_numbered_pair(printed, repetitions):
    printed = tuple(printed)
    pair = received_fork_pair(printed, repetitions, flow_fork_word, "recovered cubic flows")
    if max(pair.costs) == 0:
        return pair
    prior = dependent_fork_numbered_pair(printed, repetitions)
    return min((prior, pair), key=lambda p: (max(p.costs), sum(p.costs)))
