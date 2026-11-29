"""Identify a signed ladder from full physical scopes and solve its cold row-prefix queries."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from shortened_currents_and_sampled_star_equations import native_opposite_word
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target


def online_cold_trial(rows, target, variables, rng, unsigned_bit, cap=128):
    """The predictor gets earlier accepted (scope, bit) records and one unsigned scope."""
    size = (26*variables+24)//25
    if size > len(rows):
        raise ValueError("too few available original pivots")
    position = rng.randrange(size)
    sample = rng.sample(range(len(rows)), position+1)
    degrees = defaultdict(int)
    earlier = []
    for j, i in enumerate(sample):
        sites = tuple(indices(rows[i]))
        skip = any(degrees[v] >= cap for v in sites)
        if j == position:
            if skip:
                return 0
            predicted = unsigned_bit(tuple(earlier), rows[i])
            return 1 if predicted == ((target >> i) & 1) else -1
        if not skip:
            earlier.append((rows[i], (target >> i) & 1))
            for v in sites:
                degrees[v] += 1


def restricted_scope_kinds(masks):
    by_site = defaultdict(int)
    for i, row in enumerate(masks):
        for v in indices(row):
            by_site[v] |= 1 << i
    kinds = sorted(set(by_site.values()))
    edges = [[] for _ in masks]
    for site, occurrences in enumerate(kinds):
        for i in indices(occurrences):
            edges[i].append(site)
    return kinds, edges


def restricted_omitted_probability(records, marked, weight=Fraction(1, 256)):
    """Read P(marked parity = 1) from prefix records without omitted signs or a full ladder."""
    masks = [row for row, _ in records] + [marked]
    kinds, edges = restricted_scope_kinds(masks)
    if any(not 1 <= len(e) <= 2 for e in edges):
        return None
    factors = {tuple(e):[1, 1] for e in edges}
    for e, (_, target) in zip(edges[:-1], records, strict=True):
        pair = factors[tuple(e)]
        pair[target] *= weight.denominator
        pair[1 ^ target] *= weight.numerator
    graph = nx.Graph()
    graph.add_nodes_from(range(len(kinds)))
    graph.add_edges_from(e for e in factors if len(e) == 2)

    def split(nodes):
        if len(nodes) <= 4:
            return tuple(sorted(nodes)), []
        for k in range(5):
            for chosen in combinations(sorted(nodes), k):
                parts = list(nx.connected_components(graph.subgraph(nodes-set(chosen))))
                if any(2*len(c) > len(nodes) for c in parts):
                    continue
                children = [split(c) for c in parts]
                if any(c is None for c in children):
                    return None
                return chosen, children
        return None

    tree = split(set(graph))
    if tree is None:
        return None

    def count(node, previous):
        chosen, children = node
        part = 0
        for mask in range(1 << len(chosen)):
            current = previous | {v:(mask >> j) & 1 for j, v in enumerate(chosen)}
            local = 1
            for e, pair in factors.items():
                if all(v in current for v in e) and any(v in chosen for v in e):
                    local *= pair[sum(current[v] for v in e) % 2]
            part += local*prod(count(child, current) for child in children)
        return part

    total = count(tree, {})
    factors[tuple(edges[-1])][0] = 0
    return Fraction(count(tree, {}), total)


def weighted_choice(values, rng):
    total = sum(values)
    if total == 0:
        raise ValueError("the prescribed conditional event has zero mass")
    which = rng.randrange(total)
    for i, weight in enumerate(values):
        if which < weight:
            return i
        which -= weight
    raise ArithmeticError("invalid integer sampling mass")


def complete_bundle_edges(checks):
    occurrence = defaultdict(list)
    for i, p in enumerate(checks.pivots):
        slots = {abs(v) for v in checks.slots[p]}
        if len(slots) != 60:
            raise ValueError("each observed star must contain sixty distinct sites")
        for v in slots:
            occurrence[v].append(i)
    by_column = defaultdict(list)
    for v, col in occurrence.items():
        by_column[tuple(col)].append(v)
    bundles = sorted((sorted(g) for g in by_column.values()), key=tuple)
    if not bundles or any(len(g) != 30 for g in bundles):
        raise ValueError("the exterior columns must group in sets of thirty")
    group = {v:j for j, sites in enumerate(bundles) for v in sites}
    edges = [tuple(sorted({group[abs(v)] for v in checks.slots[p]})) for p in checks.pivots]
    if any(len(e) != 2 for e in edges):
        raise ValueError("a complete pivot must contain two full exterior bundles")
    return bundles, edges


def native_bundle_preimage(checks, bundles, edges, bundle):
    result = native_opposite_word(checks)
    if result is None or result[0]:
        return None
    _, raw = result
    edge_of = dict(zip(checks.pivots, edges, strict=True))
    partners = defaultdict(lambda: defaultdict(set))
    for p, a, b in checks.model.rows:
        part = partners[edge_of[abs(p)]]
        part[abs(a)].add(abs(b))
        part[abs(b)].add(abs(a))
    high = {v:1 ^ raw[v] for v in checks.sites}
    for j, sites in enumerate(bundles):
        if sum(high[v] for v in sites) % 2 == bundle[j]:
            continue
        incident = [part for edge, part in partners.items() if j in edge]
        free = next((v for v in sites if all(len(part[v]) > 1 for part in incident)), None)
        if free is None:
            return None
        high[free] ^= 1
    return checks.round_word({v:1+2*bit for v, bit in high.items()})


class SignedLadder:
    def __init__(self, checks):
        self.checks = checks
        self.bundles, self.edges = complete_bundle_edges(checks)
        graph = nx.Graph(self.edges)
        if not nx.is_connected(graph) or any(degree != 3 for _, degree in graph.degree()):
            raise ValueError("the distinct edge types must form a connected cubic graph")
        rungs = []
        for u, v in graph.edges():
            squares = sum(graph.has_edge(a, b) for a in graph[u] if a != v
                          for b in graph[v] if b != u)
            if squares == 2:
                rungs.append(tuple(sorted((u, v))))
            elif squares != 1:
                raise ValueError("edge types do not have the ladder square counts")
        labels = {v:i for i, pair in enumerate(rungs) for v in pair}
        if len(labels) != 2*len(rungs) or len(labels) != len(graph) or len(rungs) < 5:
            raise ValueError("the twice-covered edges must be a spanning rung matching")
        cycle = nx.Graph()
        for u, v in graph.edges():
            if labels[u] != labels[v]:
                cycle.add_edge(labels[u], labels[v])
        if not nx.is_connected(cycle) or any(degree != 2 for _, degree in cycle.degree()):
            raise ValueError("the rung quotient must form one cycle")
        order = [0, min(cycle[0])]
        while len(order) < len(rungs):
            order.append(next(v for v in cycle[order[-1]] if v != order[-2]))
        self.rungs = [rungs[i] for i in order]
        self.links = []
        for i, rung in enumerate(self.rungs):
            other = self.rungs[(i+1) % len(self.rungs)]
            links = [(a, b, tuple(sorted((u, v)))) for a, u in enumerate(rung)
                     for b, v in enumerate(other) if graph.has_edge(u, v)]
            if {a for a, _, _ in links} != {0, 1} or {b for _, b, _ in links} != {0, 1} or len(links) != 2:
                raise ValueError("each rung interface must be a matching")
            self.links.append(links)
        self.target = odd_target(checks.model.rows, checks.pivots)

    def factors(self, active, weight):
        if not 0 < weight <= 1:
            raise ValueError("row weight must be in (0,1]")
        counts = {e:[0, 0] for e in self.edges}
        for i in active:
            counts[self.edges[i]][(self.target >> i) & 1] += 1
        return {e:[weight.numerator**miss * weight.denominator**(sum(c)-miss)
                   for miss in (c[1], c[0])] for e, c in counts.items()}

    def solve(self, factors, rng=None, pin=None):
        """Compute the integer mass and optionally draw all bundle spins exactly."""
        if pin is not None:
            edge, value = pin
            factors = factors.copy()
            factors[edge] = factors[edge].copy()
            factors[edge][1 ^ value] = 0
        n = len(self.rungs)
        unary = [[factors[e][(s ^ (s >> 1)) & 1] for s in range(4)] for e in self.rungs]
        bridge = []
        for links in self.links:
            table = []
            for s in range(4):
                weights = []
                for t in range(4):
                    mass = 1
                    for a, b, edge in links:
                        mass *= factors[edge][((s >> a) ^ (t >> b)) & 1]
                    weights.append(mass)
                table.append(weights)
            bridge.append(table)
        suffixes = []
        masses = []
        for start in range(4):
            suffix = [[0]*4 for _ in self.rungs]
            suffix[-1] = [unary[-1][s]*bridge[-1][s][start] for s in range(4)]
            for i in reversed(range(n-1)):
                suffix[i] = [unary[i][s]*sum(bridge[i][s][t]*suffix[i+1][t] for t in range(4))
                             for s in range(4)]
            suffixes.append(suffix)
            masses.append(suffix[0][start])
        total = sum(masses)
        if rng is None:
            return total, None
        start = weighted_choice(masses, rng)
        path = [start]
        suffix = suffixes[start]
        for i in range(n-1):
            path.append(weighted_choice([bridge[i][path[-1]][t]*suffix[i+1][t] for t in range(4)], rng))
        bundle = {v:(path[i] >> a) & 1 for i, rung in enumerate(self.rungs) for a, v in enumerate(rung)}
        return total, bundle

    def mismatch(self, active, marked, weight):
        factors = self.factors(active, weight)
        total, _ = self.solve(factors)
        missed, _ = self.solve(factors, pin=(self.edges[marked], 1 ^ ((self.target >> marked) & 1)))
        return Fraction(missed, total)

    def native_preimage(self, bundle):
        return native_bundle_preimage(self.checks, self.bundles, self.edges, bundle)
