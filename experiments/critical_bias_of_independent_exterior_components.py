"""Exact prices for biased row demands and a named spin law on directed triangle-free edges."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

import networkx as nx

from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


@lru_cache(maxsize=8192)
def count_tails(rates):
    weights = [Q(1)]
    for p in rates:
        weights = [(1-p)*left + p*right for left, right in zip(weights+[0], [0]+weights)]
    for i in range(len(weights)-2, 0, -1):
        weights[i] += weights[i+1]
    return tuple(weights[1:])


@lru_cache(maxsize=8192)
def bank_cost(pos, neg):
    return sum(x*y for x, y in zip(count_tails(pos), count_tails(neg), strict=True))


def two_rate(low, high, half=15):
    return bank_cost((low,)*half, (high,)*half) / (2*half)


def envelope(low, high, mean, half=15):
    """Minimum per row among mixtures of independent banks in a common rate box."""
    if not (0 <= low <= mean <= high <= 1):
        raise ValueError("invalid rate interval or measured mean")
    if low == high:
        return two_rate(low, high, half)
    mid = (low+high)/2
    mixed = two_rate(low, high, half)
    if mean <= mid:
        endpoint = two_rate(low, low, half)
        return endpoint + (mixed-endpoint)*(mean-low)/(mid-low)
    endpoint = two_rate(high, high, half)
    return mixed + (endpoint-mixed)*(mean-mid)/(high-mid)


@lru_cache(maxsize=256)
def threshold_rule(degree):
    """Maximize own-sign times one symmetric neighbor coefficient using an exact tie coin."""
    if degree < 1:
        raise ValueError("positive outgoing-slot budget required")
    own, neighbor = Q(1), Q(0)
    best = (Q(0), 0, Q(0))
    for hits in range(degree+1):
        threshold = 2*hits-degree
        dz = -2*Q(comb(degree, hits), 2**degree)
        dn = dz*threshold/degree
        tie_choices = [Q(0)]
        if dz*dn < 0:
            candidate = -(dz*neighbor+dn*own)/(2*dz*dn)
            if 0 < candidate < 1:
                tie_choices.append(candidate)
        for tie in tie_choices:
            gain = (own+dz*tie)*(neighbor+dn*tie)
            if gain > best[0]:
                best = gain, threshold, tie
        own += dz
        neighbor += dn
    return best


def majority_coefficient(degree):
    if degree < 1:
        raise ValueError("positive degree required")
    k = degree//2
    return Q(comb(2*k, k), 4**k)


def honest_flip_banks(model, representative, strength):
    """Enumerate the coherent-flip mixture on the compact, explicitly enumerable components."""
    strength = Q(strength)
    if not 0 <= strength <= 1:
        raise ValueError("the mixture weight must be a probability")
    banks = {}
    for c, sites in model.sites.items():
        if any(representative[v] not in (0,1) for v in sites):
            raise ValueError("the supplied relative word must be binary")
        size = 1 << len(sites)
        base = sum(representative[v] << i for i,v in enumerate(sites))
        weight = (1-strength)*Q(1,size)
        banks[c] = [(bits, weight + (strength/2 if bits in (base,base^(size-1)) else 0))
                    for bits in range(size)]
    return banks


def word_from_banks(model, banks):
    """Check explicit component laws, then fix a supported word by exact mean loss."""
    rates, contacts, priced = {}, defaultdict(list), {}
    for c, sites in model.sites.items():
        support = [(bits,Q(w)) for bits,w in banks[c] if w]
        if (not support or sum(w for _,w in support) != 1 or
                any(w < 0 or bits < 0 or bits >= 1 << len(sites) for bits,w in support)):
            raise ValueError("invalid component probability table")
        positions = {v:i for i,v in enumerate(sites)}
        rows = model.by_component[c]
        if len({abs(p) for p,_,_ in rows}) != len(rows):
            raise ValueError("different rows at a pivot must use different components")
        values = []
        for bits,weight in support:
            flags = {row: int(all(((bits>>positions[abs(a)])&1) == (a<0) for a in row[1:]))
                     for row in rows}
            values.append((bits,weight,flags))
        priced[c] = values
        for row in rows:
            contacts[abs(row[0])].append(row)
            rates[row] = sum(weight*flags[row] for _,weight,flags in values)

    def local(p):
        pos = tuple(sorted(rates[r] for r in contacts[p] if r[0] > 0))
        neg = tuple(sorted(rates[r] for r in contacts[p] if r[0] < 0))
        return bank_cost(pos,neg)

    initial = sum(local(p) for p in contacts)
    initial_rates = dict(rates)
    exterior = {}
    for c, values in priced.items():
        best = None
        for bits,_,flags in values:
            rates.update(flags)
            cost = sum(local(abs(row[0])) for row in flags)
            if best is None or cost < best[0]:
                best = cost, bits, flags
        _, chosen, flags = best
        rates.update(flags)
        exterior.update((v,(chosen>>i)&1) for i,v in enumerate(model.sites[c]))
    word = optimal_word(model.rows, exterior)
    loss = sum(all(word[abs(v)] == (v < 0) for v in row) for row in model.rows)
    if loss != sum(local(p) for p in contacts) or loss > initial:
        raise ArithmeticError("conditional component loss and literal score differ")
    return loss, word, initial, initial_rates


def bounded_orientation(graph, cap):
    """Assign each edge to its tail using capacity cap at each vertex."""
    if cap < 1:
        return None
    if max(dict(graph.degree()).values(), default=0) <= cap:
        return [(min(a,b), max(a,b)) for a,b in graph.edges()]
    network = nx.DiGraph()
    for v in graph:
        network.add_edge(v, -1, capacity=cap)
    edges = list(graph.edges())
    for i, (a,b) in enumerate(edges, 2):
        network.add_edge(0, -i, capacity=1)
        network.add_edge(-i, a, capacity=1)
        network.add_edge(-i, b, capacity=1)
    total, flow = nx.maximum_flow(network, 0, -1)
    if total != len(edges):
        return None
    return [(a,b) if flow[-i][a] else (b,a) for i,(a,b) in enumerate(edges, 2)]


def small_shores(graph):
    """Choose an entire low-degree shore in each bipartite component."""
    if not nx.is_bipartite(graph):
        return None
    color = nx.bipartite.color(graph)
    leaves = set()
    for component in nx.connected_components(graph):
        sides = [[v for v in component if color[v] == k] for k in (0,1)]
        leaves.update(min(sides, key=lambda part: max(graph.degree(v) for v in part)))
    return leaves


@lru_cache(maxsize=131072)
def sign_average(fixed_sum, remaining, threshold, tie_mean):
    """Mean threshold response after summing fair unfixed signs."""
    if fixed_sum-remaining > threshold:
        return Q(1)
    if fixed_sum+remaining < threshold:
        return Q(-1)
    first = max(0, (threshold-fixed_sum+remaining)//2 + 1)
    upper = sum(comb(remaining, j) for j in range(first, remaining+1))
    gap = threshold-fixed_sum+remaining
    equal = comb(remaining, gap//2) if 0 <= gap <= 2*remaining and gap % 2 == 0 else 0
    return Q(2*upper+equal, 2**remaining)-1 + tie_mean*Q(equal, 2**remaining)


class OrientedExterior:
    """Derandomize independent component laws using only outgoing neighbors and individual signs."""

    def __init__(self, rows, half=15, directed_cap=114, shore_cap=641, force_directed=False):
        self.model = model = ExteriorComponents(rows, half)
        self.graph = graph = nx.Graph()
        self.rows = defaultdict(list)
        direction_sign = {}
        seen = defaultdict(set)
        for c, occurrences in model.by_component.items():
            for p, a, b in occurrences:
                if c in seen[abs(p)] or graph.has_edge(abs(a), abs(b)):
                    raise ValueError("each pivot needs distinct components and exterior edges must be simple")
                seen[abs(p)].add(c)
                graph.add_edge(abs(a), abs(b))
                self.rows[abs(p)].append((p, a, b))
                odd_negations = (p < 0) ^ (a < 0) ^ (b < 0)
                direction_sign[frozenset((abs(a), abs(b)))] = 1 if odd_negations else -1
        if not graph:
            raise ValueError("at least one balanced star is required")
        leaves = small_shores(graph)
        if leaves is None:
            for a,b in graph.edges():
                smaller, other = (a,b) if graph.degree(a) <= graph.degree(b) else (b,a)
                if any(w in graph[other] for w in graph[smaller]):
                    raise ValueError("triangle-free exterior graph required")
        if not force_directed and leaves is not None and max(graph.degree(v) for v in leaves) <= shore_cap:
            self.degree = max(graph.degree(v) for v in leaves)
            self.anchors = set(graph)-leaves
            self.mode = "shore"
            edges = [(v,w) for v in leaves for w in graph[v]]
            self.radius = majority_coefficient(self.degree)
            self.threshold, self.tie_mean = 0, Q(0)
        else:
            self.degree = directed_cap
            self.anchors = set()
            self.mode = "directed"
            edges = bounded_orientation(graph, self.degree)
            if edges is None:
                raise ValueError("the exterior graph exceeds both orientation budgets")
            self.radius, self.threshold, tie = threshold_rule(self.degree)
            self.tie_mean = 1-2*tie
        self.out = defaultdict(list)
        self.head = {}
        for a,b in edges:
            key = frozenset((a,b))
            self.out[a].append((b, direction_sign[key]))
            self.head[key] = b
        self.root_influence = defaultdict(set)
        self.site_influence = defaultdict(set)
        for p, rows_here in self.rows.items():
            for _,a,b in rows_here:
                for v in (abs(a),abs(b)):
                    self.site_influence[v].add(p)
                    if self.mode == "directed" or v in self.anchors:
                        self.root_influence[v].add(p)
                    for u,_ in self.out[v]:
                        self.root_influence[u].add(p)

    def site_mean(self, v, roots, override=None):
        def known(u):
            if override is not None and override[0] == u:
                return override[1]
            return roots.get(u)
        own = known(v)
        if v in self.anchors:
            return Q(own or 0)
        total, free = 0, self.degree
        for u, sign in self.out[v]:
            value = known(u)
            if value is not None:
                total += sign*value
                free -= 1
        if self.mode == "shore":
            return sign_average(total, free, 0, Q(0))
        if own is not None:
            return own*sign_average(own*total, free, self.threshold, self.tie_mean)
        return (sign_average(total, free, self.threshold, self.tie_mean)
                - sign_average(-total, free, self.threshold, self.tie_mean))/2

    def row_probability(self, a, b, roots, means=None):
        def miss(literal, mean):
            return (1-(mean if literal > 0 else -mean))/2
        if means is not None:
            return miss(a, means[abs(a)])*miss(b, means[abs(b)])
        shared = self.head[frozenset((abs(a),abs(b)))]
        options = (roots[shared],) if shared in roots else (-1,1)
        return sum(miss(a, self.site_mean(abs(a), roots, (shared,x))) *
                   miss(b, self.site_mean(abs(b), roots, (shared,x))) for x in options)/len(options)

    def cost(self, pivot, roots, means=None):
        pos, neg = [], []
        for p,a,b in self.rows[pivot]:
            (pos if p > 0 else neg).append(self.row_probability(a,b,roots,means))
        return bank_cost(tuple(sorted(pos)), tuple(sorted(neg)))

    def starting_loss(self):
        low, high = (1-self.radius)/4, (1+self.radius)/4
        return len(self.model.rows)*two_rate(low, high, self.model.half)

    def word(self):
        roots = {}
        prior = dict.fromkeys(self.rows, self.starting_loss()/len(self.rows))

        def cheaper(values, key, plus_probability, affected, means):
            if plus_probability == 0 or plus_probability == 1:
                values[key] = Q(1) if plus_probability else Q(-1)
                return
            values[key] = Q(-1)
            minus = {p: self.cost(p, roots, means) for p in affected}
            if sum(minus.values()) <= sum(prior[p] for p in affected):
                prior.update(minus)
            else:
                values[key] = Q(1)
                for p, cost in minus.items():
                    prior[p] = (prior[p]-(1-plus_probability)*cost)/plus_probability

        for v in sorted(self.root_influence):
            cheaper(roots, v, Q(1,2), self.root_influence[v], None)
        means = {v: self.site_mean(v, roots) for v in self.graph}
        for v in sorted(means):
            cheaper(means, v, (1+means[v])/2, self.site_influence[v], means)
        exterior = {v: int(mean == 1) for v,mean in means.items()}
        word = optimal_word(self.model.rows, exterior)
        loss = sum(all(word[abs(v)] == (v < 0) for v in row) for row in self.model.rows)
        if loss != sum(prior.values()) or loss > self.starting_loss():
            raise ArithmeticError("literal word and conditional price differ")
        return loss, word


def oriented_physical_word(printed, **options):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    law = OrientedExterior(rows, **options)
    loss, word = law.word()
    return loss, _physical_word(printed, rows, decorated, mapping, word, loss), law
