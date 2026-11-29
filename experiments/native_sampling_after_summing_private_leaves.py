"""Exact full draws and relative counts for signed five-row sources with one free leaf per edge."""

from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import isqrt, prod
from random import SystemRandom

from counting_cubic_fano_port_words import PortDeletion
from native_heat_bath_with_unbounded_source_degree import bernoulli, probability
from thermal_fano_exterior_sampling import ceil_log2
from winding_at_signed_five_row_junctions import BITS, COLD, complete_source_word, thermal_table


def uniform_rank(cuts, rng):
    """Number of ordered rational cuts below one common uniform variate."""
    low, scale = 0, 1
    while True:
        low = (low << 24) + rng.getrandbits(24)
        scale <<= 24
        first = bisect_right(cuts, F(low, scale))
        last = bisect_left(cuts, F(low + 1, scale))
        if first == last:
            return first


@cache
def bath_cuts(g, positive, negative):
    small, middle, large = g
    least = (large / middle)**positive * (small / middle)**negative
    step = middle**2 / (small * large)
    return tuple(probability(least * step**k) for k in range(positive + negative + 1))


class PrivateLeafLaw:
    """Recognize an unpinned occurrence-one literal per row, preserving its printed position."""

    def __init__(self, clauses, decorated=False, pins=None, t=COLD):
        self.clauses = tuple(tuple(row) for row in clauses)
        if not self.clauses or any(len(row) != 3 or len(set(map(abs, row))) != 3
                                   or 0 in row for row in self.clauses):
            raise ValueError("expected nonempty proper signed source triples")
        occurrences = Counter(abs(lit) for row in self.clauses for lit in row)
        self.pins = dict(pins or {})
        if not self.pins.keys() <= occurrences.keys() or any(b not in BITS for b in self.pins.values()):
            raise ValueError("expected Boolean pins on named source sites")
        self.decorated, self.t = decorated, F(t)
        if not 0 < self.t < 1:
            raise ValueError("expected activity strictly between zero and one")
        self.h = thermal_table(decorated, self.t)
        self.g = tuple(a + b for a, b in zip(self.h, self.h[1:]))
        g0, g1, g2 = self.g
        self.cross = g0 * g2 / g1**2
        if self.cross >= 1:
            raise ValueError("the increasing threshold maps require a repulsive literal table")
        self.edges = []
        for row in self.clauses:
            leaf = next((lit for lit in reversed(row) if occurrences[abs(lit)] == 1
                         and abs(lit) not in self.pins), None)
            if leaf is None:
                raise ValueError("each clause needs an unpinned occurrence-one site")
            first, second = (lit for lit in row if lit != leaf)
            self.edges.append((first, second, leaf))
        core = sorted({abs(lit) for edge in self.edges for lit in edge[:2]})
        self.ports = tuple(v for v in core if v not in self.pins)
        self.fields = {v: [F(1), F(1)] for v in self.ports}
        self.neighbors = {v: {} for v in self.ports}
        self.bath_edges = {v: [] for v in self.ports}
        positive = Counter()
        for first, second, _ in self.edges:
            for left, right in ((first, second), (second, first)):
                v, w = abs(left), abs(right)
                if v in self.pins:
                    continue
                positive[v] += left > 0
                self.bath_edges[v].append((w, int((left < 0) != (right < 0))))
                mat = tuple(tuple(self.g[(a ^ (left < 0)) + (b ^ (right < 0))]
                                  for b in BITS) for a in BITS)
                if w in self.pins:
                    for a in BITS:
                        self.fields[v][a] *= mat[a][self.pins[w]]
                elif w in self.neighbors[v]:
                    old = self.neighbors[v][w]
                    self.neighbors[v][w] = tuple(tuple(old[a][b] * mat[a][b] for b in BITS)
                                                  for a in BITS)
                else:
                    self.neighbors[v][w] = mat
        self.degree = max(map(len, self.bath_edges.values()), default=0)
        self.cuts = {v: bath_cuts(self.g, positive[v], len(self.bath_edges[v]) - positive[v])
                     for v in self.ports}

    def contracts(self, children):
        return children <= 1 or (children-1)**2 < (children+1)**2 * self.cross

    def weight(self, free):
        """Full pinned partition summand at one free core word."""
        if set(free) != set(self.ports) or any(b not in BITS for b in free.values()):
            raise ValueError("expected every free core bit exactly once")
        core = self.pins | free
        counts = Counter((core[abs(u)] ^ (u < 0)) + (core[abs(v)] ^ (v < 0))
                         for u, v, _ in self.edges)
        return (1 << (len(self.edges)+1)) * prod(self.g[j]**n for j, n in counts.items())

    def restore(self, free, rng):
        sources = self.pins | free
        for u, v, leaf in self.edges:
            j = (sources[abs(u)] ^ (u < 0)) + (sources[abs(v)] ^ (v < 0))
            sources[abs(leaf)] = bernoulli(self.h[j+1] / self.g[j], rng) ^ (leaf < 0)
        return complete_source_word(self.clauses, self.decorated, self.t, sources, rng)

    def update(self, state, v, rank):
        fixed = sum(state[w] == target for w, target in self.bath_edges[v])
        missing = sum(state[w] is None for w, _ in self.bath_edges[v])
        state[v] = 1 if rank <= fixed else 0 if rank > fixed + missing else None

    def perfect_core(self, rng):
        if not self.contracts(self.degree):
            raise ValueError("single-site sweep contraction exceeds its uniform degree bound")
        history = []
        while True:
            extension = [tuple(uniform_rank(self.cuts[v], rng) for v in self.ports)
                         for _ in range(max(1, len(history)))]
            history = extension + history
            state = self.pins | dict.fromkeys(self.ports)
            for sweep in history:
                for v, rank in zip(self.ports, sweep):
                    self.update(state, v, rank)
            if None not in state.values():
                return {v: state[v] for v in self.ports}

    def relative_partition(self, epsilon):
        if not 0 < epsilon <= 1:
            raise ValueError("relative error must lie in (0,1]")
        if self.contracts(max(1, self.degree-1)):
            return LeafDeletion(self).partition(epsilon)
        return CoreForest(self).partition()

    def sample(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        if self.contracts(self.degree):
            return self.restore(self.perfect_core(rng), rng)
        if self.contracts(max(1, self.degree-1)):
            return LeafDeletion(self).sample(rng)
        return CoreForest(self).sample(rng)


class LeafDeletion(PortDeletion):
    """Use the existing telescoping recursion and rejection race with the leaf bond bounds."""

    def __init__(self, law):
        self.law = law
        self.initial = {v: w[1] / w[0] for v, w in law.fields.items()}
        children = max(1, law.degree-1)
        if not law.contracts(children):
            raise ValueError("the self-avoiding deletion tree reaches its branching threshold")
        cross = law.cross
        bits = 16
        while True:
            scale = 1 << bits
            lower = F(isqrt((cross.numerator * scale**2) // cross.denominator), scale)
            self.rate = children * (1-lower) / (1+lower)
            if self.rate < 1:
                break
            bits *= 2
        ratios = [x/y for x, y in zip(law.g, law.g[1:])]
        radius = law.degree * ceil_log2(max(ratios + [1/q for q in ratios]))
        self.initial_error = 2 * len(self.initial) * radius


class CoreForest:
    """Sum and draw the residual forest at any degree, including after committing root reports."""

    def __init__(self, law):
        self.law = law
        self.parent, self.order = {}, []
        for root in law.ports:
            if root in self.parent:
                continue
            self.parent[root] = None
            stack = [root]
            while stack:
                v = stack.pop()
                self.order.append(v)
                for w in law.neighbors[v]:
                    if w == self.parent[v]:
                        continue
                    if w in self.parent:
                        raise ValueError("the remaining free core contains a cycle")
                    self.parent[w] = v
                    stack.append(w)
        self.odds = {v: a[1]/a[0] for v, a in law.fields.items()}
        for w in reversed(self.order):
            v = self.parent[w]
            if v is not None:
                pair = law.neighbors[v][w]
                child = self.odds[w]
                self.odds[v] *= (pair[1][0]+pair[1][1]*child) / (pair[0][0]+pair[0][1]*child)

    def one(self, v, parent_value):
        odds = self.odds[v]
        w = self.parent[v]
        if w is not None:
            edge = self.law.neighbors[v][w]
            odds *= edge[1][parent_value]/edge[0][parent_value]
        return probability(odds)

    def partition(self):
        free = dict.fromkeys(self.order, 0)
        return self.law.weight(free) / prod(1-self.one(v, 0) for v in self.order)

    def sample(self, rng):
        free = {}
        for v in self.order:
            free[v] = bernoulli(self.one(v, free.get(self.parent[v], 0)), rng)
        return self.law.restore(free, rng)
