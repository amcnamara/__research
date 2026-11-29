"""Medial smoothings, their regular half-clique words and the sparse native print."""

from fractions import Fraction
from math import prod

import networkx as nx

from regular_completions_on_half_clique_permissions import factor_cycles, normalized
from sparse_signed_clauses_for_regular_completion_loss import SwitchWireColors


class PlaneCompletions:
    """Each pair of consecutive darts 2e, 2e+1 is an edge of the plane graph."""

    def __init__(self, rotations):
        self.rotations = tuple(tuple(row) for row in rotations)
        darts = [d for row in self.rotations for d in row]
        if (not darts or any(not row for row in self.rotations) or len(darts) % 2
                or sorted(darts) != list(range(len(darts)))):
            raise ValueError("expected a nonempty rotation system with paired numbered darts")
        self.m = len(darts)//2
        self.vertices = len(self.rotations)
        self.vertex = {d: v for v, row in enumerate(self.rotations) for d in row}
        self.successor = {a: b for row in self.rotations for a, b in zip(row, row[1:]+row[:1])}
        if self.components((1 << self.m)-1) != 1:
            raise ValueError("expected a connected plane graph")
        visited = set()
        faces = 0
        for d in darts:
            if d not in visited:
                faces += 1
                while d not in visited:
                    visited.add(d)
                    d = self.successor[d ^ 1]
        if self.vertices - self.m + faces != 2:
            raise ValueError("the rotation system does not embed in the sphere")
        self.terminals = 4*self.m
        self.n = 8*self.m
        self.switches = {e: ((4*e, 4*e+2), (4*e+1, 4*e+3)) for e in range(self.m)}
        forced = []
        for d in darts:
            start = 2*d+1
            p = self.terminals+2*d
            end = 2*self.successor[d]
            forced.extend(((start, p), (p, p+1), (p+1, end)))
        self.forced = normalized(forced)
        self.optional = normalized((a, b) for aa, bb in self.switches.values() for a in aa for b in bb)

    @classmethod
    def from_simple(cls, graph):
        if graph.is_multigraph() or graph.is_directed() or nx.number_of_selfloops(graph):
            raise ValueError("use an explicit dart rotation for loops or parallel edges")
        planar, embedding = nx.check_planarity(graph)
        if not planar:
            raise ValueError("expected a planar graph")
        darts = {}
        for e, (u, v) in enumerate(graph.edges()):
            darts[u, v], darts[v, u] = 2*e, 2*e+1
        return cls(tuple(darts[u, v] for v in embedding.neighbors_cw_order(u)) for u in graph)

    def components(self, mask):
        subgraph = nx.Graph()
        subgraph.add_nodes_from(range(self.vertices))
        subgraph.add_edges_from((self.vertex[2*e], self.vertex[2*e+1])
                                for e in range(self.m) if mask >> e & 1)
        return nx.number_connected_components(subgraph)

    def settings(self, mask):
        return {e: (mask >> e) & 1 for e in self.switches}

    def factor(self, settings):
        return self.forced | normalized(
            (a, bb[i ^ int(bool(settings.get(e)))]) for e, (aa, bb) in self.switches.items()
            for i, a in enumerate(aa))

    def rings(self, mask):
        return factor_cycles(self.n, self.factor(self.settings(mask)))

    def half_set(self, mask, orientations):
        rings = self.rings(mask)
        return {v for ring, side in zip(rings, orientations, strict=True) for v in ring[side::2]}

    def length_polynomial(self, x):
        """Sum the two choices per loop, with total length of the second choice marked."""
        return sum(prod(1+x**(len(r)//4) for r in self.rings(mask)) for mask in range(1 << self.m))


def stretched_rows(graph, length):
    """Realize length through proper balanced signed equalities along the fixed paths."""
    if type(length) is not int or length < 1:
        raise ValueError("positive integral stretch required")
    wires = SwitchWireColors(graph)
    m = graph.m
    chains = {v: tuple(m + (v-m-1)*length + j + 1 for j in range(length))
              for v in range(m+1, wires.sites+1)}
    rows = []
    for mode, a, b in wires.rows:
        left, right = chains[abs(a)][0], chains[abs(b)][-1]
        rows.append((mode, -left if a < 0 else left, -right if b < 0 else right))
    dummy = m+2*m*length
    for chain in chains.values():
        for a, b in zip(chain, chain[1:]):
            dummy += 1
            for pad in (dummy, -dummy):
                rows.extend(((a, -b, pad), (-a, b, pad)))
    return tuple(rows)


def at_two(points):
    """Interpolate Q(2) from distinct (z,Q(z)) pairs using rational arithmetic."""
    return sum(value * prod(Fraction(2-other, z-other) for other, _ in points if other != z)
               for z, value in points)


def recover_ground_count(m, wall_ratio, length_scores):
    points = []
    for length, score in enumerate(length_scores, 1):
        x = Fraction(wall_ratio)**length
        points.append((x+1/x, score/x**m))
    if len(points) != m+1 or len(set(z for z, _ in points)) != len(points):
        raise ValueError("need m+1 distinct reciprocal interpolation points")
    return at_two(points)


def recover_bare_count(m, active, idle, power_sums, *, prime=None):
    """Project exact repetition scores onto zero selected loss, over Q or a prime field."""
    powers = range(0, 2*m+1, 2)

    def reduce(x):
        return x if prime is None else x % prime

    def divide(x, y):
        return Fraction(x, y) if prime is None else x * pow(y, -1, prime) % prime

    roots = [(j, reduce(active**j * idle**h)) for j in powers for h in powers]
    if len({r for _, r in roots}) != len(roots) or len(power_sums) != len(roots):
        raise ValueError("need distinct bases and one power sum for each basis element")
    # All roots are known. Division of their product by X-r gives each Lagrange numerator.
    poly = [1]
    for _, r in roots:
        following = [0]*(len(poly)+1)
        for i, a in enumerate(poly):
            following[i] = reduce(following[i] - r*a)
            following[i+1] = a
        poly = following
    count = 0
    for j, r in roots:
        if j != 0:
            continue
        coeff = [0] * len(roots)
        coeff[-1] = 1
        for i in range(len(coeff)-2, -1, -1):
            coeff[i] = reduce(poly[i+1] + r*coeff[i+1])
        denom = 0
        for a in reversed(coeff):
            denom = reduce(r*denom + a)
        count = reduce(count + divide(reduce(sum(c*s for c, s in zip(coeff, power_sums))), denom))
    return count
