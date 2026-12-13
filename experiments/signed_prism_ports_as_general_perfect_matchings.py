"""Sample actual measured prism words using unweighted undirected perfect matchings."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

import networkx as nx

from binary_features_in_the_measured_planar_sat_reference import feature_expressions
from general_graph_perfect_matching_counts_for_prism_ports import annealed_count
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, ReceivedMatchingReference, grouped_tables, indicator_columns,
    rational_index, remove_forced,
)


def recovered_rows(law, old, logical):
    """Merge equal linear parts. Keep each remaining affine dependency as an XOR."""
    fills, tokens, columns, target = indicator_columns(law, old, logical)
    try:
        expressions = feature_expressions(columns, target)
    except ValueError as error:
        if str(error) != "inconsistent feature parities":
            raise
        raise EmptyShore("contradictory indicator equations on this shore") from error
    groups = defaultdict(list)
    for j, expression in enumerate(expressions):
        groups[expression >> 1].append((j, expression & 1))
    grouped = [(bool(mask), entries) for mask, entries in groups.items()]
    size, tables = grouped_tables(fills, tokens, grouped)
    fixed, tables = remove_forced(tables)
    names = {mask: r for r, mask in enumerate(m for m in groups if m)}
    constraints = []
    for mask, root in names.items():
        if mask.bit_count() < 2:
            continue
        variables = [root]
        while mask:
            bit = mask & -mask
            variables.append(names[bit])
            mask ^= bit
        target = sum(fixed.get(r, 0) for r in variables) % 2
        constraints.append((tuple(r for r in variables if r not in fixed), target))
    return tables, set(range(size)) - fixed.keys(), constraints


def choices_for(table):
    """A missing binary corner has a third, private choice at the center."""
    arity = len(table.roots)
    for center in product((0, 1), repeat=arity):
        choices = [tuple(b ^ int(i == j) for j, b in enumerate(center)) for i in range(arity)]
        if arity == 2 and len(table.words) == 3:
            choices.append(center)
        if set(choices) == table.words.keys():
            return center, choices
    raise ValueError("the residual filling table is not an exact-one row or a binary corner")


class PortGraph:
    """Rows have prescribed outgoing parity. Every free half-edge goes to one parity check."""

    def __init__(self):
        self.graph = nx.Graph()
        self.ends = defaultdict(list)
        self.factors = defaultdict(list)
        self.taps = {}
        self.required = 0

    def vertex(self):
        v = len(self.graph)
        self.graph.add_node(v)
        return v

    def parity_slots(self, arity, target):
        """Each triangle requires odd external degree. Propagate one carry per slot."""
        if not arity:
            if target:
                raise EmptyShore("inconsistent nullary parity")
            return []
        slots = []
        previous = None
        for _ in range(arity):
            u, v, w = self.vertex(), self.vertex(), self.vertex()
            self.graph.add_edges_from(((u, v), (v, w), (w, u)))
            if previous is not None:
                self.graph.add_edge(previous, u)
            previous = w
            slots.append(v)
        if (arity & 1) ^ target:
            self.graph.add_edge(previous, self.vertex())
        return slots

    def add_parity(self, roots, target):
        self.required ^= target
        for root, v in zip(roots, self.parity_slots(len(roots), target), strict=True):
            self.ends[root].append((v, 0))

    def add_row(self, table):
        center, choices = choices_for(table)
        row = self.vertex()
        self.required ^= 1
        roots = list(table.roots)
        if len(choices) > len(roots):
            roots.append(("vacancy", row))
            center += (0,)
        for root, empty, key in zip(roots, center, choices, strict=True):
            self.ends[root].append((row, empty))
            self.add_factor(root, 1 - empty, len(table.words[key]))

    def add_factor(self, root, bit, multiplicity):
        if multiplicity > 1:
            self.factors[root].append((bit, multiplicity))

    def install_wire(self, root, left, right):
        """Odd length copies occupancy, even length reverses it. A used detour has m choices."""
        u, first = left
        v, last = right
        factors = self.factors[root]
        if first == last and not factors and not self.graph.has_edge(u, v):
            self.graph.add_edge(u, v)
            self.taps[root] = u, v, first
            return
        lengths = [1] * (2 * len(factors) + 3 + (first ^ last))
        for j, (bit, multiplicity) in enumerate(factors):
            lengths[2*j + 1 + (bit ^ first)] = multiplicity
        path = [u] + [self.vertex() for _ in lengths[1:]] + [v]
        self.taps[root] = u, path[1], first
        for a, b, multiplicity in zip(path[:-1], path[1:], lengths, strict=True):
            if multiplicity == 1:
                self.graph.add_edge(a, b)
            else:
                for _ in range(multiplicity):
                    x, y = self.vertex(), self.vertex()
                    self.graph.add_edges_from(((a, x), (x, y), (y, b)))

    def finish(self):
        loose = []
        for root, ends in self.ends.items():
            if len(ends) == 1:
                loose.append(root)
            elif len(ends) == 2:
                self.required ^= ends[0][1] ^ ends[1][1]
            else:
                raise ValueError("a port has more than two nonunary incidences")
        for root, v in zip(loose, self.parity_slots(len(loose), self.required), strict=True):
            self.ends[root].append((v, self.ends[root][0][1]))
        for root, (left, right) in self.ends.items():
            self.install_wire(root, left, right)

    def values(self, mate):
        return {r: empty ^ int(mate[u] == v) for r, (u, v, empty) in self.taps.items()}


def feasible(graph):
    return len(graph) % 2 == 0 and 2 * len(nx.max_weight_matching(graph, maxcardinality=True)) == len(graph)


def exact_count(graph):
    """Finite diagnostic used on small minors."""
    adjacency = {v: frozenset(graph[v]) for v in graph}

    @cache
    def visit(active):
        if not active:
            return 1
        v = min(active, key=lambda i: len(adjacency[i] & active))
        return sum(visit(active - {u, v}) for u in adjacency[v] & active)

    return visit(frozenset(graph))


class GeneralCount:
    def __init__(self, size, epsilon, rng, estimate=None):
        self.relative = epsilon / (64 * (size + 1))
        self.failure = epsilon / (64 * (size + 1)**2)
        self.rng = rng
        self.estimate = estimate
        self.memo = {}

    def __call__(self, graph):
        key = frozenset(graph), frozenset(map(frozenset, graph.edges()))
        if key not in self.memo:
            if not graph:
                answer = 1
            elif self.estimate is None and len(graph) <= 48:
                answer = exact_count(graph)
            elif not feasible(graph):
                answer = 0
            else:
                estimate = self.estimate or annealed_count
                value = Fraction(estimate(graph, self.relative, self.failure, self.rng))
                answer = max(1, min(value, prod(range(1, len(graph), 2))))
            self.memo[key] = answer
        return self.memo[key]


def draw_matching(graph, count, rng):
    """Delete an actual adjacent pair only when its residual graph admits a perfect matching."""
    work = graph.copy()
    mate = {}
    while work:
        u = min(work, key=work.degree.__getitem__)
        options = list(work[u])
        weights = []
        for v in options:
            minor = work.copy()
            minor.remove_nodes_from((u, v))
            weights.append(count(minor))
        v = options[rational_index(weights, rng)]
        mate[u], mate[v] = v, u
        work.remove_nodes_from((u, v))
    return mate


class GeneralShore:
    def __init__(self, law, old, logical):
        self.n, self.old = law.n, old
        self.tables, roots, self.constraints = recovered_rows(law, old, logical)
        self.constant = 1
        self.ports = ports = PortGraph()
        for variables, target in self.constraints:
            ports.add_parity(variables, target)
        for table in self.tables:
            if not table.roots:
                self.constant *= len(table.words[()])
            elif len(table.roots) == 1:
                for bit in (0, 1):
                    ports.add_factor(table.roots[0], bit, len(table.words[(bit,)]))
            else:
                ports.add_row(table)
        self.independent = {}
        for r in roots - ports.ends.keys():
            factors = ports.factors[r]
            weights = [prod(m for value, m in factors if value == b) for b in (0, 1)]
            self.independent[r] = weights
            self.constant *= sum(weights)
        ports.finish()
        self.graph = ports.graph
        if not feasible(self.graph):
            raise EmptyShore("the recovered graph has no perfect matching")

    def mass(self, count):
        return self.constant * count(self.graph)

    def draw(self, count, rng):
        values = self.ports.values(draw_matching(self.graph, count, rng))
        for r, weights in self.independent.items():
            values[r] = draw_index(weights, rng)
        word = self.old
        for j, table in enumerate(self.tables):
            key = tuple(values[r] for r in table.roots)
            word |= rng.choice(table.words[key]) << (self.n + 12*j)
        return word


class GeneralMatchingReference(ReceivedMatchingReference):
    shore_type = GeneralShore

    def logical_draw(self, rng, *, epsilon=Fraction(1, 100), estimate=None):
        epsilon = Fraction(epsilon)
        if not 0 < epsilon < 1:
            raise ValueError("total variation accuracy must lie strictly between zero and one")
        size = sum(len(s.graph) for s in self.shores)
        return self.choose_logical(rng, GeneralCount(size, epsilon, rng, estimate))


def draw_numbered_general_matching(printed, pins, observations, rng, **options):
    reader = NumberedCyclicSAT(printed)
    model = GeneralMatchingReference(reader, pins, observations)
    return reader.native.complete(model.draw(rng, **options))
