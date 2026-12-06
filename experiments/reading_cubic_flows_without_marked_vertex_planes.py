"""Recognize cubic vertex cuts after recovering hidden binary columns on signed edge planes."""

from collections import deque
from itertools import combinations

import networkx as nx

from affine_tables_after_signed_fork_cycles import extend_fork_assignment, lift_fork_bits, received_fork_pair
from binary_column_base_packing import LinearBasis, set_bits
from binary_coordinates_of_unmarked_quaternary_lines import binary_sheet_coordinates
from css_regular_recognition import linear_solve
from minimum_normal_coordinates_on_signed_fork_rings import read_domains
from parity_directions_for_weighted_native_loss import insert, reduce_form
from recovering_cubic_flows_from_signed_fork_planes import (
    color_observed_sheet, colors_of_block, cubic_block_graph, flow_fork_numbered_pair,
)


def nonseparating_triple(columns, triple):
    """Contract the triple in the cographic matrix, dual to deleting its edges in the graph."""
    removed = set(triple)
    contracted = {}
    for h in triple:
        insert(h, 0, contracted)
    remaining = [reduce_form(h, 0, contracted)[0] for h in columns if h not in removed]
    if len(remaining) <= 1:
        return True
    span = LinearBasis()
    components = nx.utils.UnionFind(range(len(remaining)))
    for i, h in enumerate(remaining):
        residual, expression = span.reduce(h)
        if residual:
            span.insert(h, i)
        else:
            components.union(i, *set_bits(expression))
    return len({components[i] for i in range(len(remaining))}) == 1


def plane_dual(graph):
    """Return a simple face adjacency graph and the two labelled faces of each primal edge."""
    planar, embedding = nx.check_planarity(graph)
    if not planar:
        raise ValueError("the recovered nonbipartite cubic block is not planar")
    edge_face = {}
    visited = set()
    next_face = 0
    for u in embedding:
        for v in embedding[u]:
            if (u, v) in visited:
                continue
            boundary = embedding.traverse_face(u, v, visited)
            for a, b in zip(boundary, boundary[1:] + boundary[:1]):
                edge_face[a, b] = next_face
            next_face += 1
    faces = {}
    for u, v, name in graph.edges.data("name"):
        left, right = edge_face[u, v], edge_face[v, u]
        if left == right:
            raise ValueError("a recovered bridge borders the same face twice")
        faces[name] = left, right
    dual = nx.Graph()
    dual.add_nodes_from(range(next_face))
    dual.add_edges_from(faces.values())
    return dual, faces


def four_colors(dual, record):
    """Color a planar graph by reducing vertices of degree at most four and pricing its 5-core."""
    remaining = dual.copy()
    stack = []
    while remaining:
        v = min(remaining, key=lambda w: (remaining.degree(w), w))
        if remaining.degree(v) > 4:
            break
        stack.append((v, tuple(remaining[v])))
        remaining.remove_node(v)
    record["largest_core"] = max(record["largest_core"], len(remaining))
    if len(remaining) > 12 + len(dual).bit_length()//2:
        raise ValueError("the dual 5-core exceeds the implemented polynomial enumeration budget")
    colors = {}
    def fill_core():
        if len(colors) == len(remaining):
            return True
        def priority(w):
            used = {colors[u] for u in remaining[w] if u in colors}
            return len(used), remaining.degree(w), -w
        v = max((w for w in remaining if w not in colors), key=priority)
        used = {colors[w] for w in remaining[v] if w in colors}
        for value in sorted(set(range(4))-used):
            colors[v] = value
            if fill_core():
                return True
        colors.pop(v, None)
        return False
    if not fill_core():
        raise ArithmeticError("a planar dual core admitted no four-coloring")

    for v, neighbors in reversed(stack):
        hosts = {colors[w]: w for w in neighbors}
        vacant = set(range(4))-hosts.keys()
        if vacant:
            colors[v] = min(vacant)
            continue
        for p, q in combinations(range(4), 2):
            component = {hosts[p]}
            pending = deque(component)
            while pending:
                for w in dual[pending.popleft()]:
                    if w not in component and colors.get(w) in (p, q):
                        component.add(w)
                        pending.append(w)
            if hosts[q] not in component:
                for w in component:
                    colors[w] = q if colors[w] == p else p
                colors[v] = p
                record["kempe_changes"] += 1
                break
        else:
            raise ArithmeticError("all opposite color pairs linked around a deleted plane vertex")
    if any(colors[u] == colors[v] for u, v in dual.edges):
        raise ArithmeticError("face recoloring left a monochromatic edge")
    return colors


def color_cubic_columns(columns, record):
    columns = set(columns)
    triples = [(a,b,a^b) for a,b in combinations(sorted(columns),2)
               if b < (a^b) and a^b in columns]
    shadow = nx.Graph()
    for triple in triples:
        shadow.add_edges_from(combinations(triple, 2))
    if set(shadow) != columns:
        raise ValueError("a received column belongs to no three-edge cut")
    record.update(triples=len(triples), stars=0, separating=0, planar_blocks=0,
                  bipartite_blocks=0, largest_core=0, kempe_changes=0)
    def color_block(candidates):
        if len(candidates) == 1:
            record["stars"] += 1
            return colors_of_block(candidates)
        local = {h for triad in candidates for h in triad}
        stars = [p for p in candidates if nonseparating_triple(local, p)]
        record["stars"] += len(stars)
        record["separating"] += len(candidates)-len(stars)
        if not stars or {h for p in stars for h in p} != local:
            raise ValueError("the nonseparating triples do not supply every cubic edge")
        graph = cubic_block_graph(stars)
        if nx.is_bipartite(graph):
            record["bipartite_blocks"] += 1
            return colors_of_block(stars)
        dual, contacts = plane_dual(graph)
        palette = four_colors(dual, record)
        record["planar_blocks"] += 1
        return {h: palette[u]^palette[v] for h, (u,v) in contacts.items()}

    colors = {}
    for block in nx.connected_components(shadow):
        local = [p for p in triples if p[0] in block]
        palette, _ = color_observed_sheet(shadow.subgraph(block), local, color_block)
        colors.update(palette)
    return colors


def unmarked_flow_solution(equations, holes, record=None):
    recovered = binary_sheet_coordinates(holes)
    marks = {}
    for hole in holes:
        for ray, value in hole.items():
            if marks.setdefault(ray, value) != value:
                raise ValueError("a duplicated edge plane has incompatible marked corners")
    if linear_solve([*equations, *marks.items()]) is None:
        raise ValueError("the received forbidden corners have no common signed origin")
    report = {} if record is None else record
    report.update(classes=len(recovered.planes), rotation_nullity=recovered.rotation_nullity,
                  marked_ones=sum(marks.values()))
    colors = color_cubic_columns(recovered.columns, report)
    output = list(equations)
    for h, (a,b) in zip(recovered.columns, recovered.rays, strict=True):
        output.extend(((a, marks[a] ^ (colors[h] & 1)), (b, marks[b] ^ (colors[h] >> 1))))
    word = linear_solve(output)
    if word is None:
        raise ValueError("the candidate edge coloring does not extend through the actual equations")
    if any(all((word & v).bit_count() % 2 == bit for v,bit in hole.items()) for hole in holes):
        raise ValueError("the candidate hit a received forbidden corner")
    return word


def unmarked_flow_assignment(formula, record=None):
    data = read_domains(formula)
    if data is None:
        return None
    names, fixed, equations, holes = data
    word = unmarked_flow_solution(equations, holes, record)
    return lift_fork_bits(formula, names, fixed, word)


def unmarked_flow_word(counts, record=None):
    return extend_fork_assignment(counts, lambda f: unmarked_flow_assignment(f, record))


def unmarked_flow_numbered_pair(printed, repetitions):
    printed = tuple(printed)
    pair = received_fork_pair(printed, repetitions, unmarked_flow_word, "unmarked cubic flows")
    if max(pair.costs) == 0:
        return pair
    prior = flow_fork_numbered_pair(printed, repetitions)
    return min((prior, pair), key=lambda p: (max(p.costs), sum(p.costs)))
