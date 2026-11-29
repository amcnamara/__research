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
        self.histograms = tuple(Counter(self.losses[terminals::4]) for terminals in range(4))
        self.flat = all(h == self.histograms[0] for h in self.histograms)
        self.histogram = tuple(sorted(self.histograms[0].items()))
        self.support = tuple(sorted(set(self.losses)))

    @lru_cache(maxsize=256)
    def terminal_masses(self, weight):
        masses = integer_weights(self.support, weight)
        return tuple(sum(count*masses[k] for k, count in hist.items()) for hist in self.histograms)

    def local_mean(self, weight, joint):
        masses = integer_weights(self.support, weight)
        totals = self.terminal_masses(weight)
        if self.flat:
            return Fraction(sum(k*count*masses[k] for k, count in self.histogram), totals[0])
        return sum(joint[j]*Fraction(sum(k*c*masses[k] for k,c in hist.items()), totals[j])
                   for j,hist in enumerate(self.histograms))

    def failed(self, index, sign, weight, joint):
        masses = integer_weights(self.support, weight)
        totals = self.terminal_masses(weight)
        return sum(joint[j]*Fraction(sum(masses[self.losses[k]] for k in range(j, 64, 4)
                                         if LOCAL_BITS[k][index] != sign), totals[j]) for j in range(4))

    def sample(self, outside, weight, rng):
        terminals = outside[self.vertices[0]] + 2*outside[self.vertices[1]]
        local = tuple(range(terminals, 64, 4))
        masses = integer_weights(self.support, weight)
        draw = local[weighted_choice([masses[self.losses[i]] for i in local], rng)]
        return {v: (draw >> j) & 1 for j, v in enumerate(self.vertices) if j >= 2}


class BaseComponent:
    def __init__(self, vertices, blocks):
        self.vertices = tuple(sorted(vertices))
        self.position = {v: i for i, v in enumerate(self.vertices)}
        self.blocks = tuple(blocks)

    def boundary(self, word, a, b):
        return ((word >> self.position[a]) & 1) + 2*((word >> self.position[b]) & 1)

    @lru_cache(maxsize=24)
    def masses(self, weight):
        factors = [(block.vertices[:2], block.terminal_masses(weight)) for block in self.blocks]
        return tuple(prod(table[self.boundary(word, *ports)] for ports, table in factors)
                     for word in range(1 << len(self.vertices)))

    @lru_cache(maxsize=96)
    def joint(self, a, b, weight):
        total = [0]*4
        for word, mass in enumerate(self.masses(weight)):
            total[self.boundary(word, a, b)] += mass
        scale = sum(total)
        return tuple(Fraction(value, scale) for value in total)


class DiamondFactors:
    """Recover the four private spins and the two terminals of every received block."""

    @classmethod
    def from_masks(cls, records, *args, **kwargs):
        records = tuple(records)
        _, scopes = restricted_scope_kinds([row for row, _ in records])
        if any(len(s) != 2 for s in scopes):
            raise ValueError("each row must link two identifiable groups of identical columns")
        return cls([(tuple(s), sign) for s, (_, sign) in zip(scopes, records, strict=True)], *args, **kwargs)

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


class DiamondBulkLaw(DiamondFactors):
    """Verify local boundary polynomials and sum the surviving bounded components."""

    def __init__(self, records, component_limit=None):
        super().__init__(records)
        limit = 1+4*(len(self.parents)+1).bit_length()
        if component_limit is not None:
            limit = min(component_limit, limit)
        active = nx.Graph()
        by_parent = defaultdict(list)
        for block in self.blocks:
            if not block.flat:
                a, b = block.vertices[:2]
                active.add_edge(a, b)
                by_parent[a].append(block)
        self.component_of = {}
        self.components = []
        for part in nx.connected_components(active):
            if len(part) > limit:
                raise ValueError("the nonconstant boundary loss enumerators join too many base vertices")
            component = BaseComponent(part, (block for v in part for block in by_parent[v]))
            self.component_of.update(dict.fromkeys(part, component))
            self.components.append(component)

    def joint(self, block, weight):
        a, b = block.vertices[:2]
        part = self.component_of.get(a)
        if part is None or self.component_of.get(b) is not part:
            return (Fraction(1, 4),)*4
        return part.joint(a, b, weight)

    def failed(self, index, weight):
        edge, sign = self.records[index]
        block, j = self.lookup[edge]
        weight = Fraction(weight)
        return block.failed(j, sign, weight, self.joint(block, weight))

    def mean_loss(self, weight):
        weight = Fraction(weight)
        return sum(block.local_mean(weight, self.joint(block, weight))
                   for block in self.blocks)/len(self.records)

    def normalized_mass(self, weight):
        weight = Fraction(weight)
        flat_mass = prod(block.terminal_masses(weight)[0] for block in self.blocks if block.flat)
        active_mass = prod(Fraction(sum(c.masses(weight)), 1 << len(c.vertices)) for c in self.components)
        scale = prod(16*weight.denominator**max(block.support) for block in self.blocks)
        return Fraction(flat_mass, scale)*active_mass

    def sample(self, weight, rng):
        weight = Fraction(weight)
        spins = {v: rng.randrange(2) for v in self.parents}
        for component in self.components:
            word = weighted_choice(component.masses(weight), rng)
            spins.update({v:(word >> j) & 1 for j, v in enumerate(component.vertices)})
        for block in self.blocks:
            spins.update(block.sample(spins, weight, rng))
        return spins
