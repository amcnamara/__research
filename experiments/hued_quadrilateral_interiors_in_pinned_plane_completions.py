"""Compress unmarked, three-colorable triangulated four-sided disks in a face dual."""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product

import networkx as nx

from eliminating_closed_quaternary_components import _elimination_order
from prescribed_edges_in_plane_cubic_even_factors import edge
from regular_completions_on_half_clique_permissions import normalized
from surface_four_color_queries_for_pinned_plane_completions import coloring_to_native


def cycle_key(cycle):
    cycle = tuple(cycle)
    return min(w[i:] + w[:i] for w in (cycle, cycle[::-1]) for i in range(4))


def squares(graph):
    middles = defaultdict(list)
    for v in graph:
        for a, b in combinations(graph[v], 2):
            middles[edge(a, b)].append(v)
    return {cycle_key((a, x, b, y)) for (a, b), vs in middles.items()
            for x, y in combinations(vs, 2)}


class HuedDisk:
    """A verified triangulated disk and the three-coloring propagated from one triangle."""

    @classmethod
    def recognize(cls, graph, rim):
        if (len(rim) != 4 or len(set(rim)) != 4
                or any(not graph.has_edge(rim[i-1], rim[i]) for i in range(4))):
            return None
        # A degree-four apex caps the proposed outer cycle. A simple planar graph
        # attaining the edge bound is a sphere triangulation with a unique rotation.
        if (graph.is_multigraph() or nx.number_of_selfloops(graph)
                or graph.number_of_edges() != 3*len(graph)-7):
            return None
        closed = nx.Graph(graph)
        apex = max(closed) + 1
        closed.add_edges_from((apex, v) for v in rim)
        planar, rotation = nx.check_planarity(closed)
        if not planar or cycle_key(tuple(rotation.neighbors_cw_order(apex))) != cycle_key(rim):
            return None

        seen, thirds = set(), defaultdict(list)
        seed = None
        for a, b in rotation.edges():
            if (a, b) in seen:
                continue
            face = rotation.traverse_face(a, b, seen)
            if len(face) != 3:
                return None
            if apex in face:
                continue
            seed = tuple(face)
            for i in range(3):
                thirds[edge(face[i-2], face[i-1])].append(face[i])
        hue = dict(zip(seed, range(3), strict=True))
        pending = deque(combinations(seed, 2))
        visited = set()
        while pending:
            a, b = pending.popleft()
            pair = edge(a, b)
            if pair in visited:
                continue
            visited.add(pair)
            if hue[a] == hue[b]:
                return None
            for c in thirds[pair]:
                expected = 3-hue[a]-hue[b]
                if c in hue and hue[c] != expected:
                    return None
                hue[c] = expected
                pending.extend(((a, c), (b, c)))
        if set(hue) != set(graph) or any(hue[a] == hue[b] for a, b in graph.edges):
            return None
        return cls(graph, tuple(rim), hue)

    def __init__(self, graph, rim, hue):
        if hue[rim[0]] != hue[rim[2]]:
            rim = rim[1:] + rim[:1]
        self.graph = graph
        self.rim = rim
        self.hue = hue
        self.alternating = hue[rim[1]] == hue[rim[3]]
        self.diagonal = graph.has_edge(rim[1], rim[3])

    def admits(self, values):
        a, b, c, d = values
        if any(x not in range(4) for x in values) or {a, c} & {b, d}:
            return False
        if self.diagonal and b == d:
            return False
        return (a == c or b == d) if self.alternating else (a == c or b != d)

    def extend(self, values):
        if not self.admits(values):
            return None
        a, b, c, d = values
        x, y, _, z = (self.hue[v] for v in self.rim)
        if self.alternating:
            other, = {0, 1, 2}-{x, y}
            by_hue = {x:a, y:b, other:min(set(range(4))-set(values))}
        elif b == d:
            left, right = sorted(set(range(4))-{a, b})
            by_hue = {x:a, y:left, z:right}
        else:
            by_hue = {x:a, y:b, z:d}
        word = {v:by_hue[h] for v, h in self.hue.items()}
        word.update(zip(self.rim, values, strict=True))
        return word

    def representative(self):
        """Return a wheel or an octahedron with the designated edge removed."""
        a, b, c, d = self.rim
        graph = nx.cycle_graph(self.rim)
        p = max(self.rim)+1
        if self.diagonal:
            graph.add_edge(b, d)
        elif self.alternating:
            graph.add_edges_from((p, v) for v in self.rim)
        else:
            q = p+1
            graph.add_edges_from(((p, q), (p, a), (p, c), (p, d),
                                  (q, a), (q, c), (q, b)))
        return graph


def remove_disks(graph, protected):
    graph = nx.Graph(graph)
    protected = set(protected)
    disks = []
    while True:
        candidates = []
        for ring in squares(graph):
            rim = set(ring)
            parts = list(nx.connected_components(nx.restricted_view(graph, rim, [])))
            if len(parts) > 1:
                candidates.extend((len(part), ring, part) for part in parts
                                  if not part & protected)
        candidates.sort(key=lambda item:(-item[0], item[1], min(item[2])))
        for _, ring, part in candidates:
            disk = HuedDisk.recognize(graph.subgraph(part | set(ring)).copy(), ring)
            if disk is not None:
                disks.append(disk)
                protected.update(ring)
                graph.remove_nodes_from(part)
                break
        else:
            return graph, disks


def eliminate(graph, pins, disks, width_limit):
    constraints = []
    for a, b in graph.edges:
        banned = edge(a, b) in pins
        constraints.append(((a, b), {(i, j) for i, j in product(range(4), repeat=2)
                                      if i != j and not (banned and i^j == 1)}))
    for disk in disks:
        table = {c for c in product(range(4), repeat=4) if disk.admits(c)}
        constraints.append((disk.rim, table))
    labels = sorted(graph)
    indices = {v:i for i, v in enumerate(labels)}
    neighbors = [set() for v in labels]
    for scope, _ in constraints:
        for a, b in combinations(scope, 2):
            neighbors[indices[a]].add(indices[b])
            neighbors[indices[b]].add(indices[a])
    order_ids, width = _elimination_order(neighbors, None)
    if width > width_limit:
        return width, None, None
    order = [labels[i] for i in order_ids]
    pos = {v:i for i, v in enumerate(order)}
    buckets = {v:[] for v in order}
    for scope, table in constraints:
        buckets[min(scope, key=pos.get)].append((scope, table))
    trace = []
    for v in order:
        bucket = buckets.pop(v)
        union = {a for scope, _ in bucket for a in scope} | {v}
        later = tuple(sorted(union-{v}, key=pos.get))
        all_sites = (v, *later)
        indexed = [(tuple(all_sites.index(a) for a in scope), table) for scope, table in bucket]
        choices = {}
        for rest in product(range(4), repeat=len(later)):
            for value in range(4):
                row = (value, *rest)
                if all(tuple(row[j] for j in idx) in table for idx, table in indexed):
                    choices[rest] = value
                    break
        if not choices:
            return width, False, None
        trace.append((v, later, choices))
        if later:
            buckets[later[0]].append((later, choices))
    word = {}
    for v, later, choices in reversed(trace):
        word[v] = choices[tuple(word[w] for w in later)]
    return width, True, word


@dataclass
class Decision:
    yes: bool | None
    core_size: int
    width: int
    disks: tuple
    faces: dict | None = None
    native: tuple | None = None


def solve(plane, pins, width_limit, *, compress=True):
    pins = normalized(pins)
    if width_limit < 0 or not pins <= plane.dual.keys():
        raise ValueError("expected a nonnegative width limit and original cubic edges")
    graph = nx.Graph()
    graph.add_nodes_from(range(len(plane.faces)))
    graph.add_edges_from(plane.dual.values())
    if nx.number_of_selfloops(graph):
        return Decision(False, len(graph), 0, ())
    marked = normalized(plane.dual[e] for e in pins)
    protected = {v for pair in marked for v in pair}
    core, disks = remove_disks(graph, protected) if compress else (graph, [])
    width, yes, faces = eliminate(core, marked, disks, width_limit)
    result = Decision(yes, len(core), width, tuple(disks), faces)
    if yes:
        for disk in reversed(disks):
            values = tuple(faces[v] for v in disk.rim)
            faces.update(disk.extend(values))
        result.native = coloring_to_native(plane, pins, faces)
    return result
