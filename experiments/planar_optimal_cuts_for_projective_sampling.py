"""Count and unrank maximum cuts and certify single-spin ties in a connected planar graph."""

from math import prod

import networkx as nx

from planar_cold_clause_partition import planar_augmentation
from recovering_the_cut_graph_from_unpinned_projective_signs import edge_orientation


class PlanarCutBlock:
    def __init__(self, edges):
        self.real = {tuple(sorted(e)) for e in edges}
        self.vertices = {v for pair in self.real for v in pair}
        self.order, self.joins, self.tree = planar_augmentation(dict.fromkeys(self.real, 1))
        self.digit = len(self.vertices) + 1
        self.mask = (1 << self.digit) - 1
        self.fields = self.weights()
        packed = self.mass(self.fields)
        self.uncut = ((packed & -packed).bit_length() - 1) // self.digit
        self.count = self.coefficient(packed, self.uncut)

    def weights(self, marked=None):
        local = sum(marked in edge for edge in self.real)
        return [(1 << (self.digit * (local + 1 + int(marked in edge))), 1)
                if edge in self.real else (1, 1) for edge in self.order]

    def mass(self, fields, pins=None):
        if self.joins is None:
            return fields[0][pins[0]] if pins and 0 in pins else sum(fields[0])
        value = self.joins.mass(fields, pins)
        if value.denominator != 1:
            raise ArithmeticError("integer cut weights produced a fractional total")
        return value.numerator

    def coefficient(self, packed, degree):
        return (packed >> (self.digit * degree)) & self.mask

    def incident_counts(self, vertex):
        degree = sum(vertex in edge for edge in self.real)
        packed = self.mass(self.weights(vertex))
        return {s for s in range(degree + 1)
                if self.coefficient(packed, (degree + 1) * self.uncut + s)}

    def unrank(self, rank):
        pins, bits = {}, {self.tree[0][0]: 0}
        for a, b, edge in self.tree:
            pins[edge] = 0
            zero = self.coefficient(self.mass(self.fields, pins), self.uncut)
            if rank >= zero:
                rank -= zero
                pins[edge] = 1
            bits[b] = bits[a] ^ pins[edge]
        if rank:
            raise ArithmeticError("rank did not resolve to one spanning-tree word")
        return [(a, b, 1 - 2 * (bits[a] ^ bits[b])) for a, b in self.real]


class PlanarOptimalCuts:
    def __init__(self, order, edges):
        if type(order) is not int or order < 2:
            raise ValueError("expected at least two numbered vertices")
        edges = tuple(edges)
        graph = nx.Graph()
        graph.add_nodes_from(range(order))
        graph.add_edges_from(edges)
        if (len(graph) != order or graph.number_of_edges() != len(edges)
                or not nx.is_connected(graph) or nx.number_of_selfloops(graph)):
            raise ValueError("expected a connected simple graph on the supplied vertex range")
        self.graph = graph
        self.blocks = [PlanarCutBlock(block) for block in nx.biconnected_component_edges(graph)]
        self.uncut = sum(block.uncut for block in self.blocks)
        self.count = 2 * prod(block.count for block in self.blocks)

    def unrank(self, rank):
        if not 0 <= rank < self.count:
            raise ValueError("maximum-cut word rank out of range")
        rank, root = divmod(rank, 2)
        products = []
        for block in self.blocks:
            rank, local = divmod(rank, block.count)
            products.extend(block.unrank(local))
        signs = edge_orientation(len(self.graph), products)
        return tuple(root ^ int(s < 0) for s in signs)

    def tied_vertices(self):
        ties = []
        for vertex, degree in self.graph.degree():
            if degree % 2:
                continue
            totals = {0}
            for block in self.blocks:
                if vertex in block.vertices:
                    incident = block.incident_counts(vertex)
                    totals = {a + b for a in totals for b in incident}
            if degree // 2 in totals:
                ties.append(vertex)
        return tuple(ties)
