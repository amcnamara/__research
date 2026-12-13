"""Keep a vertex cover of each measured Hasse diagram, and one bit for the shore."""

from fractions import Fraction as F

import networkx as nx

from cancelling_large_exponents_in_measured_prism_orders import ReceivedResidualReference
from compressing_log_supermodular_weights_with_hamming_distance import HammingProposal, Support
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import rational_index


def cover_sites(dag):
    """Choose a cover at most twice optimal, testing either one-sided cover as well."""
    lower = {u for u, v in dag.edges}
    upper = {v for u, v in dag.edges}
    endpoints = set()
    for u, v in dag.edges:
        if u not in endpoints and v not in endpoints:
            endpoints.update((u, v))
    return min((lower, upper, endpoints), key=len)


class Retained:
    def __init__(self, shore, start):
        self.shore = shore
        graph = nx.transitive_reduction(shore.poset)
        keep = cover_sites(graph)
        index = self.index = {v: start+i for i, v in enumerate(v for v in graph if v in keep)}
        self.orders = [(i, index[u]) for v, i in index.items()
                       for u in nx.ancestors(graph, v) if u in keep]
        self.missing = []
        for v in graph:
            if v not in keep:
                down = sum(1 << index[u] for u in graph.pred[v])
                up = sum(1 << index[u] for u in graph.succ[v])
                self.missing.append((v, down, up))

    def calculate(self, x, rng=None):
        if any(x >> i & 1 and not (x >> j & 1) for i, j in self.orders):
            return F(0), set()
        active = {v for v, i in self.index.items() if x >> i & 1}
        mass = F(self.shore.constant)
        for v in active:
            mass *= self.shore.weights[v]
        for v, down, up in self.missing:
            zero = int(not (up & x))
            one = self.shore.weights[v] if not (down & ~x) else F(0)
            if not (zero or one):
                return F(0), set()
            mass *= zero+one
            if rng is not None and rational_index((zero, one), rng):
                active.add(v)
        return mass, active


class JoinedMarginals:
    def __init__(self, shores, minimum):
        self.parts = []
        indices = 0
        arcs = []
        for shore in shores:
            part = Retained(shore, indices)
            arcs.extend(part.orders)
            self.parts.append(part)
            indices += len(part.index)
        self.marker = indices
        if len(shores) == 2:
            arcs.extend((indices, i) for i in self.parts[0].index.values())
            arcs.extend((i, indices) for i in self.parts[1].index.values())
            indices += 1
        self.support = Support(indices, arcs)
        # Each mass counts actual local words at one old shore, with at most three per edge.
        bits = 2*len(shores[0].tables)+1
        self.proxy = HammingProposal(indices, bits, self.weight, minimum, support=self.support)

    def weight(self, x):
        if self.support.close(x) != x:
            return F(0)
        return self.parts[x >> self.marker].calculate(x)[0]

    def trial(self, sampler, error, rng):
        x = self.proxy.trial(sampler, error, rng)
        if x is None:
            return None
        part = self.parts[x >> self.marker]
        _, active = part.calculate(x, rng)
        return part.shore.restore(active, rng)


class ReceivedHammingReference(ReceivedResidualReference):
    def __init__(self, reader, pins, observations, *, minimum, weight=None):
        super().__init__(reader, pins, observations, weight=weight)
        self.minimum = minimum

    def ground_proposal(self):
        return JoinedMarginals(self.shores, self.minimum)


def sample_pair(printed, pins, observations, pair, rng, *, sampler, minimum, epsilon):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedHammingReference(reader, pins, observations, minimum=minimum)
    named = model.draw(rng, sampler=sampler, epsilon=epsilon)
    _, word = reader.native.complete(named)
    return tuple(word[i] for i in pair)
