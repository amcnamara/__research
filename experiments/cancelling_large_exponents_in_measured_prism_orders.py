"""Compress a measured implication order for a positive log-supermodular draw.

The supplied sampler takes (dimension, rational_bit_bound, evaluate_mask, tv, rng)
and returns an integer mask. The small enumerator is just a test implementation.
"""

from fractions import Fraction as F
from math import prod

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import (
    ReceivedMatchingReference, port_tables, rational_index, remove_forced,
)
from weighted_order_ideals_on_measured_prism_implications import oriented, remove_implied


def enumerate_masks(d, bound, evaluate, tv, rng):
    if d > 20:
        raise ValueError("test enumeration exceeds twenty bits")
    return rational_index([evaluate(i) for i in range(1 << d)], rng)


def dyadic_floor(value):
    value = F(value)
    if value <= 0:
        raise ValueError("nonpositive shore ratio")
    e = value.numerator.bit_length() - value.denominator.bit_length()
    if F(2)**e > value:
        e -= 1
    return e, value / (F(2)**e)


class OrderShore:
    """Keep the original named tables even after the order is recovered."""

    def __init__(self, law, old, logical):
        self.old, self.n = old, law.n
        size, raw = port_tables(law, old, logical)
        fixed, tables = remove_forced(raw)
        roots = set(range(size))-fixed.keys()
        pins, self.tables = remove_implied(roots, tables)
        data = oriented(roots-pins.keys(), self.tables)
        self.constant, self.flip, self.poset, self.where, self.weights = data

    def restore(self, selected, rng=None):
        values = {v: int(i in selected) ^ self.flip[v] for v, i in self.where.items()}
        word = self.old
        for j, table in enumerate(self.tables):
            words = table.words[tuple(values[v] for v in table.roots)]
            choice = words[0] if rng is None else rng.choice(words)
            word |= choice << (self.n+12*j)
        return word


class ResidualCuts:
    """Each index is in the source set iff selected. Each arc u->v requires u <= v."""

    def __init__(self, scores, constraints):
        self.scores = tuple(scores)
        self.constraints = tuple(constraints)
        n = self.n = len(scores)
        cap = self.cap = n+3
        source, sink = n, n+1
        network = nx.DiGraph()
        network.add_nodes_from(range(n+2))
        total = sum(max(0, a) for a in scores)
        for i, a in enumerate(scores):
            if a > 0:
                network.add_edge(source, i, capacity=a)
            elif a < 0:
                network.add_edge(i, sink, capacity=-a)
        for u, v in self.constraints:
            network.add_edge(u, v, capacity=total+cap)
        R = nx.algorithms.flow.preflow_push(network, source, sink)
        self.optimum = total-R.graph["flow_value"]
        self.arcs = tuple((i, j, a["capacity"]-a["flow"]) for i, j, a in R.edges(data=True)
                          if a["capacity"] > a["flow"])
        self.capped = tuple((i, j, min(c, cap)) for i, j, c in self.arcs)
        self.bits = 1+sum(c for _, _, c in self.capped)

    def penalty(self, x, *, capped=True):
        if not 0 <= x < (1 << self.n):
            raise ValueError("out-of-range assignment")
        x |= 1 << self.n
        return sum(c for u, v, c in (self.capped if capped else self.arcs)
                   if x >> u & 1 and not (x >> v & 1))

    def evaluate(self, x):
        return F(1, 1 << self.penalty(x))

    def correction(self, x):
        if any(x >> u & 1 and not (x >> v & 1) for u, v in self.constraints):
            return F(0)
        return F(1, 1 << (self.penalty(x, capped=False)-self.penalty(x)))


class BothOrders:
    """Bit t=0 releases order zero. Bit t=1 releases order one."""

    def __init__(self, shores):
        if len(shores) not in (1, 2):
            raise ValueError("need one or two ground shores")
        self.shores = shores
        self.sites = []
        prices, arcs = [], []
        for shore in shores:
            start = len(prices)
            site = {v: start+i for i, v in enumerate(shore.poset)}
            self.sites.append(site)
            for v in site:
                e, rest = dyadic_floor(shore.weights[v])
                if rest != 1:
                    raise ValueError("expected powers of two on varying sites")
                prices.append(e)
            arcs.extend((site[v], site[u]) for u, v in shore.poset.edges)
        self.adjustment = F(1)
        self.marker = len(prices)
        if len(shores) == 2:
            # At t=1 the fixed first order is full. At t=0 the fixed second is empty.
            ratio = F(shores[1].constant, shores[0].constant)/prod(shores[0].weights.values())
            e, self.adjustment = dyadic_floor(ratio)
            prices.append(e)
            arcs.extend((self.marker, i) for i in self.sites[0].values())
            arcs.extend((i, self.marker) for i in self.sites[1].values())
        self.cut = ResidualCuts(prices, arcs)
        self.normalizer = shores[0].constant * (F(2)**self.cut.optimum)

    def unfold(self, x):
        bit = x >> self.marker
        return bit, {v for v, i in self.sites[bit].items() if x >> i & 1}

    def acceptance(self, x):
        bit = x >> self.marker
        return self.cut.correction(x)*(self.adjustment**bit)/2

    def trial(self, sampler, error, rng):
        cut = self.cut
        algorithm = enumerate_masks if cut.n <= 1 else sampler
        x = algorithm(cut.n, cut.bits, cut.evaluate, error, rng)
        a = self.acceptance(x)
        if rng.randrange(a.denominator) >= a.numerator:
            return None
        bit, selected = self.unfold(x)
        return self.shores[bit].restore(selected, rng)


class ReceivedResidualReference(ReceivedMatchingReference):
    shore_type = OrderShore

    def ground_proposal(self):
        return BothOrders(self.shores)

    def logical_draw(self, rng, *, sampler, epsilon=F(1, 100)):
        error = F(epsilon)
        if not 0 < error < 1:
            raise ValueError("need a TV target in (0,1)")
        merged = self.ground_proposal()
        anchor = self.shores[0].restore(set())
        q = self.law.q
        tail = self.fiber.logical_count*q
        if tail > 1:
            raise ValueError("expected the registered thermal bound")
        # On an exact draw, seeing the one anchor has probability 1 / ground count.
        rounds = 8*((error.denominator//error.numerator).bit_length()+2)
        for _ in range(rounds):
            ground = merged.trial(sampler, error/32, rng)
            if ground is None:
                continue
            if rational_index((1, tail), rng) == 0:
                return ground
            if ground != anchor:
                continue
            word = self.fiber.uniform_logical(rng)
            h = self.law.energy(word)-self.law.floor
            if h < 0:
                raise ArithmeticError("invalid energy floor")
            if h and rng.randrange(q.denominator**(h-1)) < q.numerator**(h-1):
                return word
        return anchor


def sample_pair(printed, pins, observations, pair, rng, *, sampler, epsilon):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedResidualReference(reader, pins, observations)
    named = model.draw(rng, sampler=sampler, epsilon=epsilon)
    _, word = reader.native.complete(named)
    return tuple(word[i] for i in pair)
