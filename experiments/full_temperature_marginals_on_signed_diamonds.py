"""Exact included-row Gibbs probabilities on detected two-terminal signed diamonds."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import prod

import networkx as nx

from cold_parity_prefixes_on_hidden_signed_ladders import restricted_scope_kinds, weighted_choice


def edge_key(a, b):
    return (a, b) if a < b else (b, a)


def edge_bits(word):
    pairs = ((0, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5))
    return tuple(((word >> a) ^ (word >> b)) & 1 for a, b in pairs)


LOCAL_BITS = tuple(edge_bits(word) for word in range(64))


@lru_cache(maxsize=128)
def integer_weights(losses, weight):
    if not 0 < weight <= 1:
        raise ValueError("a row weight must lie in (0, 1]")
    top = max(losses)
    return {k: weight.numerator**k * weight.denominator**(top-k) for k in losses}


class Diamond:
    def __init__(self, vertices, edges, counts):
        self.vertices = vertices
        self.edges = edges
        self.losses = tuple(sum(counts[e][1 ^ bit] for e, bit in zip(edges, bits, strict=True))
                            for bits in LOCAL_BITS)
        histograms = [Counter(self.losses[terminals::4]) for terminals in range(4)]
        if any(h != histograms[0] for h in histograms[1:]):
            raise ValueError("the boundary loss enumerator depends on the two external spins")
        self.histogram = tuple(sorted(histograms[0].items()))
        self.support = tuple(k for k, count in self.histogram)

    def local_mean(self, weight):
        masses = integer_weights(self.support, weight)
        total = sum(count*masses[k] for k, count in self.histogram)
        return Fraction(sum(k*count*masses[k] for k, count in self.histogram), total)

    def failed(self, index, sign, weight):
        masses = integer_weights(self.support, weight)
        total = sum(count*masses[k] for k, count in self.histogram)
        wrong = sum(masses[k] for k, bits in zip(self.losses, LOCAL_BITS, strict=True) if bits[index] != sign)
        return Fraction(wrong, 4*total)

    def sample(self, outside, weight, rng):
        terminals = outside[self.vertices[0]] + 2*outside[self.vertices[1]]
        local = tuple(range(terminals, 64, 4))
        masses = integer_weights(self.support, weight)
        draw = local[weighted_choice([masses[self.losses[i]] for i in local], rng)]
        return {v: (draw >> j) & 1 for j, v in enumerate(self.vertices) if j >= 2}


class DiamondBulkLaw:
    """Recognize the entire chart and verify all four boundary polynomials from the signs."""

    @classmethod
    def from_masks(cls, records):
        _, scopes = restricted_scope_kinds([row for row, _ in records])
        if any(len(s) != 2 for s in scopes):
            raise ValueError("each row must link two identifiable groups of identical columns")
        return cls([(tuple(s), sign) for s, (_, sign) in zip(scopes, records, strict=True)])

    def __init__(self, records):
        self.records = tuple((edge_key(*edge), sign) for edge, sign in records)
        counts = defaultdict(lambda: [0, 0])
        for edge, sign in self.records:
            if edge[0] == edge[1] or sign not in (0, 1):
                raise ValueError("a record needs two distinct endpoints and a Boolean target")
            counts[edge][sign] += 1
        graph = nx.Graph(counts.keys())
        self.blocks, self.lookup = [], {}
        internal, parents = set(), set()
        for u, v in graph.edges:
            common = set(graph[u]) & set(graph[v])
            if len(common) != 2 or graph.degree[u] != 3 or graph.degree[v] != 3:
                continue
            s, t = sorted(common)
            if graph.has_edge(s, t):
                continue
            core = {s, t, u, v}
            left, right = set(graph[s])-core, set(graph[t])-core
            if len(left) != 1 or len(right) != 1 or core & internal:
                raise ValueError("the detected four-vertex interiors must be disjoint with two connectors")
            a, b = left.pop(), right.pop()
            if a == b:
                raise ValueError("the two terminals must be distinct")
            vertices = (a, b, s, t, u, v)
            edges = tuple(edge_key(i, j) for i, j in ((a,s),(b,t),(s,u),(s,v),(t,u),(t,v),(u,v)))
            block = Diamond(vertices, edges, counts)
            self.blocks.append(block)
            for j, edge in enumerate(edges):
                if edge in self.lookup:
                    raise ValueError("a received edge occurs in two local factors")
                self.lookup[edge] = block, j
            internal.update(core)
            parents.update((a, b))
        if not self.blocks or set(counts) != self.lookup.keys() or parents & internal:
            raise ValueError("the complete received graph must be covered by two-terminal factors")
        self.parents = tuple(sorted(parents))

    def failed(self, index, weight):
        edge, sign = self.records[index]
        block, j = self.lookup[edge]
        return block.failed(j, sign, Fraction(weight))

    def mean_loss(self, weight):
        weight = Fraction(weight)
        return sum(block.local_mean(weight) for block in self.blocks)/len(self.records)

    def normalized_mass(self, weight):
        weight = Fraction(weight)
        return prod(sum(count*weight**k for k, count in block.histogram)/16 for block in self.blocks)

    def sample(self, weight, rng):
        weight = Fraction(weight)
        spins = {v: rng.randrange(2) for v in self.parents}
        for block in self.blocks:
            spins.update(block.sample(spins, weight, rng))
        return spins
