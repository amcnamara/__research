"""Condition the complete printed XOR expander on a specified compatible output word."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import SystemRandom

from known_parent_xor_gas import BITS, COLORS, DispersedRing, WeightedGas, chart_factors, chart_selector
from passive_packet_perfect_sample import coin
from physical_xor_parent_law import ParentStage, decode_gate_body


def nonpositive_direction(matrix):
    """Eliminate a symmetric integer matrix in place. Return a rational witness or None."""
    n = len(matrix)
    previous = 1
    for k in range(n):
        pivot = matrix[k][k]
        if pivot <= 0:
            v = [F(0)]*n
            v[k] = F(1)
            for i in reversed(range(k)):
                v[i] = -sum(matrix[i][j]*v[j] for j in range(i+1,k+1))/matrix[i][i]
            return tuple(v)
        for i in range(k+1, n):
            for j in range(i, n):
                entry = (pivot*matrix[i][j] - matrix[i][k]*matrix[k][j]) // previous
                matrix[i][j] = matrix[j][i] = entry
        previous = pivot
    return None


def certify_expansion(neighbors, gap=F(4,5)):
    """Certify a strict rational lower bound on the multigraph's second Laplacian eigenvalue."""
    n = len(neighbors)
    if n < 2 or max(sum(row.values()) for row in neighbors) > 8:
        raise ValueError("expected a connected parent multigraph of degree at most eight")
    # For gap=p/q, qL - pI + p*11^T is positive on constants.
    p, q = gap.numerator, gap.denominator
    matrix = [[p - q*neighbors[i][j] for j in range(n)] for i in range(n)]
    for i, row in enumerate(neighbors):
        matrix[i][i] += q*sum(row.values()) - p
    if nonpositive_direction(matrix) is not None:
        raise ValueError("the printed parent graph lacks the required spectral certificate")


def recover_gauge(count, signed_edges):
    """Solve all observed difference equations, retaining every parallel edge occurrence."""
    adjacency = [[] for _ in range(count)]
    for u, v, parity in signed_edges:
        adjacency[u].append((v, parity))
        adjacency[v].append((u, parity))
    gauge = [None]*count
    gauge[0] = 0
    pending = [0]
    while pending:
        u = pending.pop()
        for v, parity in adjacency[u]:
            bit = gauge[u] ^ parity
            if gauge[v] is None:
                gauge[v] = bit
                pending.append(v)
            elif gauge[v] != bit:
                raise ValueError("the observed output word is inconsistent on a parent cycle")
    if None in gauge:
        raise ValueError("the parent graph must be connected")
    return tuple(gauge)


class ObservedCutStage(ParentStage):
    """Three physical charts with a deterministic baseline for every free parent."""

    reference_gauge = staticmethod(recover_gauge)
    complete_observations = True
    observed_gap = F(4,5)

    def __init__(self, source, observations):
        if source.pins:
            raise ValueError("this conditioning takes all parent bits as unknown")
        super().__init__(source.base, source.reads, source.count)
        self.source = source
        groups = list(source.base.groups)
        copies = {g for g, group in enumerate(groups) if group.kind == "copy"}
        if not observations.keys() <= copies or any(x not in BITS for x in observations.values()):
            raise ValueError("each observation must identify a printed output and its bit")
        if self.complete_observations and observations.keys() != copies:
            raise ValueError("supply one observed bit at every printed output")
        if self.base.n > 256*self.count:
            raise ValueError("the selector array exceeds the original compiler size bound")
        self.neighbors = [Counter() for _ in range(self.count)]
        self.observed_neighbors = [Counter() for _ in range(self.count)]
        edges = []
        for g in sorted(copies):
            group = groups[g]
            if group.table not in ((0, 1, 1, 0), (1, 0, 0, 1)):
                raise ValueError("every observed gate must be a signed XOR")
            u, v = self.reads[g]
            if u == v:
                raise ValueError("the source omits loops")
            self.neighbors[u][v] += 1
            self.neighbors[v][u] += 1
            if g in observations:
                self.observed_neighbors[u][v] += 1
                self.observed_neighbors[v][u] += 1
                edges.append((u, v, observations[g] ^ group.table[0]))
                groups[g] = replace(group, words=tuple(w for w in group.words if w[0] == observations[g]))
        certify_expansion(self.neighbors)
        cut_exponent = self.parent_cut_exponent(copies,observations)
        gauge = self.reference_gauge(self.count, edges)
        self.anchors = ((0,)*self.count, gauge, tuple(1-x for x in gauge))
        self.base = DispersedRing(source.base.n, groups, source.base.letters, source.base.demand_after,
                                  source.base.spacer, source.base.penalty, source.base.demand_step)
        self.first_parent = self.base.n + len(self.base.letters)
        self.odds = 2*self.base.penalty / (1+self.base.penalty**2)
        bits = (self.odds.denominator // self.odds.numerator).bit_length()-1
        self.parent_rate = F(1, 1 << (bits*cut_exponent.numerator//cut_exponent.denominator))
        self.prefactors = tuple(prod(self._denominator(g, int(chart != 0), tuple(h[v] for v in scope))
                                     for g, scope in enumerate(self.reads))
                                for chart, h in enumerate(self.anchors))

    def parent_cut_exponent(self, copies, observations):
        if not self.complete_observations:
            certify_expansion(self.observed_neighbors, self.observed_gap)
        return self.observed_gap/2

    def port(self, v):
        if v < self.first_parent:
            return self.base.ports[v].union(self.first_parent+i for i in self.by_vertex[v])
        i = v-self.first_parent
        return self.parent_zones[i].union(self.first_parent+j for j in self.neighbors[i])

    def parent_word(self, chart, changed):
        return tuple(bit ^ (v in changed) for v, bit in enumerate(self.anchors[chart]))

    def parent_factor(self, chart, changed):
        if not chart:
            return self.base.penalty**len(changed)
        if 2*len(changed) > self.count:
            return F(0)
        boundary = sum(m for i in changed for j, m in self.observed_neighbors[i].items() if j not in changed)
        return self.odds**boundary

    def local_support(self, chart, component):
        changed = {v-self.first_parent for v in component if v >= self.first_parent}
        physical = frozenset(v for v in component if v < self.first_parent)
        b = int(chart != 0)
        tau, opened, groups, _, lefts = self.local(b, physical)
        s = sum(v < self.base.n for v in physical)
        factor = self.parent_factor(chart, changed) if 2*s <= self.base.n else F(0)
        return changed, s, factor, tau, opened, groups, lefts

    def activity(self, chart, component):
        changed, _, mass, tau, opened, groups, lefts = self.local_support(chart, component)
        if not mass:
            return F(0)
        h = self.parent_word(chart, changed)
        b = int(chart != 0)
        marginal = sum(self.local_ratio(b, tau, groups, h, dict(zip(lefts, values)), opened)
                       for values in product(COLORS, repeat=len(lefts)))
        return mass*self.theta**len(opened)*marginal

    def trial(self, chart, component, rng):
        changed, s, mass, tau, opened, groups, lefts = self.local_support(chart, component)
        parent_rate = self.parent_rate if chart else self.base.penalty
        if not mass or not coin(F(mass, parent_rate**len(changed)), rng):
            return False
        return self.accept_physical_marks(int(chart != 0), tau, opened, groups, lefts,
                                          self.parent_word(chart, changed), self.base.penalty**s, rng)

    def gas(self, chart):
        selector_rate = min(self.base.penalty, F(1, 2**96)) if self.base.n == 1 else self.base.penalty
        parent_rate = self.parent_rate if chart else self.base.penalty
        rates = [selector_rate]*self.base.n + [self.theta]*len(self.base.letters) + [parent_rate]*self.count
        return WeightedGas([self.port(v) for v in range(len(rates))], rates,
                           lambda c: self.activity(chart, c), lambda c, rng: self.trial(chart, c, rng))

    def canonical_parents(self, chart, support):
        b = int(chart != 0)
        flips = sum(v < self.base.n for v in support)
        ones = self.base.n-flips if b else flips
        if b != int(2*ones > self.base.n):
            return None
        changed = {v-self.first_parent for v in support if v >= self.first_parent}
        if chart and (2*len(changed) > self.count or (chart == 2 and 2*len(changed) == self.count)):
            return None
        return self.parent_word(chart, changed)

    def prepare_sampler(self):
        gases = [self.gas(i) for i in range(3)]
        choose = chart_selector(gases, self.prefactors)

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                chart = choose(rng)
                support = frozenset().union(*gases[chart].sample(gases[chart].host, rng))
                h = self.canonical_parents(chart, support)
                if h is not None:
                    return h
        return draw

    def count_interval(self, epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        if epsilon <= F(4, 1 << self.count):
            total = self.exact_count()
            return total, total
        lower = upper = 0
        for i, prefactor in enumerate(self.prefactors):
            gas = self.gas(i)
            lo = hi = prefactor
            for _, _, a, z in chart_factors(gas, epsilon / (8*len(gas.host))):
                lo *= a
                hi *= z
            lower += lo
            upper += hi
        return self.scale*lower*(1-F(1, 1 << self.count)), self.scale*upper

    def parent_probability(self, parents, epsilon):
        lo, hi = self.fixed_parents(parents).count_interval(F(epsilon, 4))
        lower, upper = self.count_interval(F(epsilon, 4))
        return F(lo, upper), min(F(1), F(hi, lower))

    def observation_probability(self, epsilon):
        lo, hi = self.count_interval(F(epsilon, 4))
        lower, upper = self.source.count_interval(F(epsilon, 4))
        return F(lo, upper), min(F(1), F(hi, lower))


def group_observations(body, output_pins, complete=True):
    copies = {names[0]: g for g, names in enumerate(body.work_ids) if body.stage.base.groups[g].kind == "copy"}
    if not output_pins.keys() <= copies.keys() or (complete and copies.keys() != output_pins.keys()):
        raise ValueError("the observations must match exactly the printed output identifiers")
    return {copies[v]: bit for v,bit in output_pins.items()}


def from_consistent_cut_clauses(clauses, spacer, demand_after, output_pins, demand_step=None):
    """Read the physical layout and a total consistent assignment indexed by printed output names."""
    body = decode_gate_body(clauses, spacer, demand_after, demand_step=demand_step)
    return replace(body, stage=ObservedCutStage(body.stage, group_observations(body, output_pins)))
