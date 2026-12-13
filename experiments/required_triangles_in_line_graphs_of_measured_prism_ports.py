"""Reconstruct general line-graph roots and enforce every required star and triangle."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, rational_index
from required_cliques_in_signed_measured_prism_conflicts import ConflictShore
from signed_prism_ports_as_general_perfect_matchings import (
    GeneralMatchingReference, PortGraph, draw_matching, feasible,
)


def root_edges(graph):
    """Return the two root endpoints for each received label. Check every adjacency."""
    seen = defaultdict(set)
    start = 0
    for part in nx.connected_components(graph):
        if len(part) == 1:
            seen[next(iter(part))].update((start, start+1))
            start += 2
            continue
        try:
            root = nx.inverse_line_graph(graph.subgraph(part).copy())
        except nx.NetworkXException as exc:
            raise ValueError("the received conflict graph is not a simple line graph") from exc
        for group in root:
            for r in group:
                seen[r].add(start)
            start += 1
    endpoints = {v: frozenset(s) for v, s in seen.items()}
    if (set(endpoints) != set(graph) or any(len(s) != 2 for s in endpoints.values())
            or len(set(endpoints.values())) != len(graph)
            or any(bool(endpoints[u] & endpoints[v]) != graph.has_edge(u, v)
                   for u, v in combinations(graph, 2))):
        raise ValueError("invalid line graph reconstruction")
    return endpoints


def restrictions(ends, requests):
    """Reduce pairwise overlaps of required triangles to mandatory endpoint tests."""
    allowed, required, cycles = set(ends), set(), set()
    for q in requests:
        if not q:
            raise EmptyShore("empty required label set")
        common = frozenset.intersection(*(ends[v] for v in q))
        if common:
            a = min(common)
            required.add(a)
            allowed.difference_update(v for v, edge in ends.items() if a in edge and v not in q)
        else:
            t = frozenset.union(*(ends[v] for v in q))
            if len(q) != 3 or len(t) != 3:
                raise ValueError("a nonstar request must use a triangle")
            cycles.add(t)
    original = len(cycles)
    remaining = []
    while cycles:
        t = cycles.pop()
        other = next((s for s in cycles if len(s & t) == 2), None)
        if other is None:
            remaining.append(t)
            continue
        cycles.remove(other)
        shared, joint = t & other, t | other
        required.update(shared)
        allowed.difference_update(v for v, edge in ends.items() if edge & shared and edge-joint)
    return allowed, required, remaining, original


def local_sets(tree, vertex_count, labels, allowed, hole, removed):
    """Choose the two consumed root vertices of every triangle by leaf elimination."""
    order = list(nx.dfs_preorder_nodes(tree))
    parent = nx.dfs_predecessors(tree, order[0])
    for use in (0, 1) if removed else (0,):
        demand = {i: (2 if i >= vertex_count else int(i != hole)) for i in tree}
        used = defaultdict(list)

        def consume(a, b):
            if a > b:
                a, b = b, a
            used[b].append(a)
            demand[a] -= 1
            demand[b] -= 1

        if use:
            consume(*removed)
        for i in reversed(order[1:]):
            if demand[i] == 1:
                consume(i, parent[i])
        if any(demand.values()):
            continue
        picks = frozenset(labels[frozenset(s)] for s in used.values())
        if picks <= allowed:
            yield picks


def blocks(ends, allowed, triangles):
    """A connected component uses all vertices or leaves exactly one interface."""
    labels = {e: r for r, e in ends.items()}
    vertices = set().union(*ends.values())
    n = len(vertices)
    assert vertices == set(range(n))
    incidence = nx.empty_graph(n)
    for j, triangle in enumerate(triangles, n):
        incidence.add_edges_from((v, j) for v in triangle)
    for part in nx.connected_components(incidence):
        tree = incidence.subgraph(part).copy()
        free = len(part & vertices) - 2*len(part-vertices)
        if free < 0:
            raise EmptyShore("the required triangles need more vertices than available")
        assert free in (0, 1)
        if free == 1:
            options = {}
            for vertex in sorted(part & vertices):
                for selected in local_sets(tree, n, labels, allowed, vertex, None):
                    assert vertex not in options
                    options[vertex] = selected
            yield free, options
        else:
            edge = nx.find_cycle(tree)[0]
            tree.remove_edge(*edge)
            yield free, list(local_sets(tree, n, labels, allowed, None, edge))


class TriangleProgram:
    def __init__(self, graph, weights, requests):
        self.ends = root_edges(graph)
        allowed, required, triangles, self.triangle_count = restrictions(self.ends, requests)
        self.remaining = len(triangles)
        self.port = PortGraph()
        self.scale = F(1)
        self.closed = []
        self.read = []
        self.boundary = {}

        def price(picks):
            return prod((weights[r] for r in picks), start=F(1))

        def choice(vertices, picks):
            token = len(self.read)
            self.read.append(picks)
            for v in vertices:
                self.port.ends[token].append((v, 0))
            w = price(picks)
            e = w.numerator.bit_length()-w.denominator.bit_length()
            if w != F(2)**e:
                raise ValueError("expected products of original doubled lists")
            # Pay negative exponents on the unused branch with a common rescaling.
            if e < 0:
                self.scale *= w
            for _ in range(abs(e)):
                self.port.add_factor(token, int(e > 0), 2)

        for free, options in blocks(self.ends, allowed, triangles):
            if not options:
                raise EmptyShore("no legal internal triangle choices")
            if not free:
                masses = [price(s) for s in options]
                self.scale *= sum(masses)
                self.closed.append((options, masses))
                continue
            u = self.port.vertex()
            self.port.required ^= 1
            for hole, inside in options.items():
                self.boundary[hole] = u, inside
                if hole not in required:
                    choice([u], inside)
        for r in sorted(allowed):
            a, b = self.ends[r]
            if a not in self.boundary or b not in self.boundary:
                continue
            u, x = self.boundary[a]
            v, y = self.boundary[b]
            if u != v:
                choice([u, v], x | y | {r})
        self.port.finish()
        self.graph = self.port.graph
        if not feasible(self.graph):
            raise EmptyShore("the required star and triangle choices have no joint matching")

    def draw(self, count, rng):
        selected = set()
        for options, masses in self.closed:
            selected.update(options[rational_index(masses, rng)])
        mate = draw_matching(self.graph, count, rng)
        for token, used in self.port.values(mate).items():
            if used:
                selected.update(self.read[token])
        return selected


class TriangularShore(ConflictShore):
    def __init__(self, law, old, logical):
        super().__init__(law, old, logical)
        self.conflicts = self.graph
        self.program = TriangleProgram(self.conflicts, self.weights, self.required)
        self.graph = self.program.graph

    def mass(self, count):
        return self.constant*self.program.scale*count(self.graph)

    def draw(self, count, rng):
        return self.word(self.program.draw(count, rng), rng)


class ReceivedTriangularReference(GeneralMatchingReference):
    shore_type = TriangularShore


def draw_numbered_triangles(printed, pins, observations, rng, **options):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedTriangularReference(reader, pins, observations)
    return reader.native.complete(model.draw(rng, **options))
