"""Relative bipartite independent-set estimates suffice for measured implication words."""

from fractions import Fraction as F
from math import ceil

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import (
    ReceivedMatchingReference, port_tables, rational_index, remove_forced,
)
from weighted_order_ideals_on_measured_prism_implications import oriented, remove_implied


def satellites(poset, weights):
    """Edges point upwards. A new upper site is free when its lower site is selected."""
    expanded = poset.copy()
    scale = F(1)
    for j in poset:
        w = F(weights[j])
        e = w.numerator.bit_length()-w.denominator.bit_length()
        if F(2)**e != w:
            raise ValueError("expected the dyadic activities of the original varying lists")
        if e < 0:
            scale *= w
        for i in range(abs(e)):
            extra = (j, i)
            expanded.add_edge(*((j, extra) if e > 0 else (extra, j)))
    return nx.transitive_closure_dag(expanded), scale


def clone_graph(dag, k):
    """Selecting the nonempty left cell means bit 1. Right means bit 0."""
    n = len(dag)
    g = nx.empty_graph(2*n*k)
    start = {v: j*k for j, v in enumerate(dag)}
    for upper in dag:
        a = start[upper]
        for lower in (upper, *dag.pred[upper]):
            b = n*k+start[lower]
            g.add_edges_from((i, j) for i in range(a, a+k) for j in range(b, b+k))
    return g


class EstimateIdeals:
    def __init__(self, total, epsilon, oracle, rng):
        self.eta = F(epsilon)/(64*(total+1))
        self.oracle, self.rng = oracle, rng

    def __call__(self, dag):
        n = len(dag)
        if not n:
            return F(1)
        k = 2*n+ceil(8/self.eta).bit_length()
        g = clone_graph(dag, k)
        value = F(self.oracle(g, self.eta/4, self.eta, self.rng))
        estimate = value/((1 << k)-1)**n
        return min(F(1 << n), max(F(1), estimate))


class BipartiteCountShore:
    """Use the same acquired signs and weights as the dimension-two solver."""
    def __init__(self, law, old, logical):
        self.old, self.n = old, law.n
        size, raw = port_tables(law, old, logical)
        fixed, tables = remove_forced(raw)
        roots = set(range(size))-fixed.keys()
        self.pins, self.tables = remove_implied(roots, tables)
        data = oriented(roots-self.pins.keys(), self.tables)
        self.constant, self.flip, self.poset, self.where, self.weights = data
        self.expanded, self.scale = satellites(self.poset, self.weights)

    def mass(self, count):
        return self.constant*self.scale*count(self.expanded)

    def draw(self, count, rng):
        residual = self.expanded.copy()
        selected = set()
        while residual:
            vertex = next(iter(residual))
            blocks = [set(residual.succ[vertex]) | {vertex}, set(residual.pred[vertex]) | {vertex}]
            weights = [count(residual.subgraph(set(residual)-s)) for s in blocks]
            bit = rational_index(weights, rng)
            if bit:
                selected.update(blocks[1])
            residual.remove_nodes_from(blocks[bit])
        values = {v: int(i in selected) ^ self.flip[v] for v, i in self.where.items()}
        word = self.old
        for j, table in enumerate(self.tables):
            key = tuple(values[v] for v in table.roots)
            word |= rng.choice(table.words[key]) << (self.n+12*j)
        return word


class ReceivedBipartiteCountReference(ReceivedMatchingReference):
    shore_type = BipartiteCountShore

    def logical_draw(self, rng, *, oracle, epsilon=F(1, 100)):
        if not 0 < epsilon < 1:
            raise ValueError("positive accuracy below one required")
        total = sum(len(s.expanded) for s in self.shores)
        return self.choose_logical(rng, EstimateIdeals(total, epsilon, oracle, rng))


def draw_numbered_implications(printed, pins, observations, pair, rng, *, oracle, epsilon):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedBipartiteCountReference(reader, pins, observations)
    named = model.draw(rng, oracle=oracle, epsilon=epsilon)
    _, word = reader.native.complete(named)
    return tuple(word[i] for i in pair)
