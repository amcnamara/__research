"""Read weighted independent sets with compulsory clique hits on a measured SAT prism."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

import networkx as nx

from all_matching_sizes_on_measured_sat_prism_ports import size_layers
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, ReceivedMatchingReference, port_tables, rational_index, remove_forced,
)


def occupied_graph(roots, tables):
    """Solve for the meaning of occupied. Return the constant, activities and compulsory hits."""
    graph = nx.Graph()
    graph.add_nodes_from(sorted(roots))
    unary = {r: [1, 1] for r in roots}
    links = defaultdict(list)
    anchor = -1
    constant = 1
    required = []

    def link(u, v, bit):
        links[u].append((v, bit))
        links[v].append((u, bit))

    for table in tables:
        vs, rows = table.roots, table.words
        if not vs:
            constant *= len(rows[()])
        elif len(vs) == 1:
            for d in (0, 1):
                unary[vs[0]][d] *= len(rows[(d,)])
        elif len(vs) == 2:
            u, v = vs
            graph.add_edge(u, v)
            if len(rows) == 2:
                # Both columns vary after propagation. An allowed pair contains exactly one hit.
                parity, = {a ^ b for a, b in rows}
                link(u, v, parity ^ 1)
                required.append(frozenset(vs))
                for key, words in rows.items():
                    unary[u][key[0]] *= len(words)
            else:
                bad, = set(product((0, 1), repeat=2))-rows.keys()
                link(anchor, u, bad[0])
                link(anchor, v, bad[1])
        elif len(vs) == 3 and len(rows) == 3:
            hits = tuple(int(sum(col) == 1) for col in zip(*rows, strict=True))
            if any(sum(a == b for a, b in zip(key, hits, strict=True)) != 1 for key in rows):
                raise ValueError("unsupported ternary keys")
            for r, b in zip(vs, hits, strict=True):
                link(anchor, r, b)
            graph.add_edges_from(combinations(vs, 2))
            required.append(frozenset(vs))
        else:
            raise ValueError("unsupported joint service")
    occupied = {}
    for start in (anchor, *graph):
        if start in occupied:
            continue
        occupied[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v, d in links[u]:
                b = occupied[u] ^ d
                if v not in occupied:
                    occupied[v] = b
                    stack.append(v)
                elif occupied[v] != b:
                    raise ValueError("no consistent occupation gauge")
    occupied.pop(anchor)
    weights = {}
    for r, bit in occupied.items():
        constant *= unary[r][1-bit]
        weights[r] = F(unary[r][bit], unary[r][1-bit])
    return graph, tuple(required), constant, weights, occupied


class ConflictShore:
    def __init__(self, law, old, logical):
        self.n, self.old = law.n, old
        size, tables = port_tables(law, old, logical)
        fixed, self.tables = remove_forced(tables)
        active = set(range(size))-fixed.keys()
        (self.graph, self.required, self.constant,
         self.weights, self.occupied) = occupied_graph(active, self.tables)

    def word(self, chosen, rng):
        word = self.old
        for j, table in enumerate(self.tables):
            key = tuple(self.occupied[r] ^ int(r not in chosen) for r in table.roots)
            word |= rng.choice(table.words[key]) << (self.n+12*j)
        return word


def small_modules(graph, limit=None):
    """Close pairs under outside distinguishers. Only take disjoint logarithmic-size blocks."""
    labels = sorted(graph)
    idx = {v: i for i, v in enumerate(labels)}
    adj = [sum(1 << idx[v] for v in graph[u]) for u in labels]
    bound = max(8, len(labels).bit_length()) if limit is None else limit
    remaining = (1 << len(labels))-1
    blocks = []
    while remaining:
        first = remaining & -remaining
        i = first.bit_length()-1
        others = remaining ^ first
        found = first
        while others:
            bit = others & -others
            others ^= bit
            group, queue = first | bit, bit
            while queue and group.bit_count() <= bound and not (group & ~remaining):
                v = queue & -queue
                changed = (adj[i] ^ adj[v.bit_length()-1]) & ~group
                queue = (queue ^ v) | changed
                group |= changed
            if not queue and group.bit_count() <= bound and not (group & ~remaining):
                found = group
                break
        blocks.append(frozenset(labels[j] for j in range(len(labels)) if found >> j & 1))
        remaining ^= found
    return blocks


def contract(graph, weights, required, blocks):
    """A selected module has to cover every restriction of every request meeting it."""
    table, owner = {}, {}
    for i, block in enumerate(blocks):
        r = min(block)
        for v in block:
            assert (graph[v].keys()-block) == (graph[r].keys()-block)
            owner[v] = i
        local = [block & s for s in required if s & block]
        ways = {}
        labels = sorted(block)
        for mask in range(1, 1 << len(block)):
            choice = frozenset(v for j, v in enumerate(labels) if mask >> j & 1)
            if any(choice.isdisjoint(q) for q in local) or any(
                    graph.has_edge(a, b) for a, b in combinations(choice, 2)):
                continue
            ways[choice] = prod(weights[v] for v in choice)
        if ways:
            table[i] = ways
    quotient = nx.Graph()
    quotient.add_nodes_from(table)
    quotient.add_edges_from((owner[a], owner[b]) for a, b in graph.edges
                            if owner[a] != owner[b] and owner[a] in table and owner[b] in table)
    needed = [frozenset(owner[v] for v in q if owner[v] in table) for q in required]
    if not all(needed):
        raise EmptyShore("no eligible block for one required clique")
    return quotient, table, needed


def mandatory_layers(quotient, table, needed):
    """Acquire a simple bipartite line representation and restrict the requested endpoint stars."""
    cliques, incidences = {}, defaultdict(set)
    for a, b in quotient.edges:
        C = frozenset({a, b} | (quotient[a].keys() & quotient[b].keys()))
        if C not in cliques:
            if any(not quotient.has_edge(u, v) for u, v in combinations(C, 2)):
                raise ValueError("the quotient neighborhoods do not give resource cliques")
            i = cliques[C] = len(cliques)
            for v in C:
                incidences[v].add(i)
    count = len(cliques)
    for v in quotient:
        if len(incidences[v]) > 2:
            raise ValueError("a quotient vertex touches more than two resources")
        while len(incidences[v]) < 2:
            incidences[v].add(count)
            count += 1
    root = nx.empty_graph(count)
    allowed = {}
    for q in needed:
        common = set.intersection(*(incidences[v] for v in q))
        if not common:
            raise ValueError("a required clique has no common endpoint")
        v = min(common)
        allowed[v] = allowed.get(v, q) & q
    ports = []
    for r in quotient:
        u, v = sorted(incidences[r])
        if all(j not in allowed or r in allowed[j] for j in (u, v)):
            root.add_edge(u, v)
            ports.append((u, v, r, sum(table[r].values())))
    layers = list(size_layers(root, ports, set(allowed)))
    if not layers:
        raise EmptyShore("the required endpoint permissions are infeasible")
    return layers


class ModuleShore(ConflictShore):
    """Executable without any external independent-set oracle."""
    def __init__(self, law, old, logical):
        super().__init__(law, old, logical)
        single = [frozenset((r,)) for r in self.graph]
        for self.blocks in (single, None):
            if self.blocks is None:
                self.blocks = small_modules(self.graph)
            self.quotient, self.table, self.needed = contract(
                self.graph, self.weights, self.required, self.blocks)
            try:
                self.layers = mandatory_layers(self.quotient, self.table, self.needed)
            except EmptyShore:
                raise
            except ValueError:
                if self.blocks is single:
                    continue
                raise
            return

    def masses(self, count):
        return [F(self.constant*count(layer.matrix), denom) for _, layer, denom in self.layers]

    def mass(self, count):
        return sum(self.masses(count))

    def draw(self, count, rng):
        _, layer, _ = self.layers[rational_index(self.masses(count), rng)]
        chosen = set()
        for r in layer.draw(count, rng):
            if r is not None:
                ways = self.table[r]
                chosen.update(tuple(ways)[rational_index(ways.values(), rng)])
        return self.word(chosen, rng)


class ReceivedModuleReference(ReceivedMatchingReference):
    shore_type = ModuleShore


def draw_numbered_modules(printed, pins, observations, rng, **options):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedModuleReference(reader, pins, observations)
    return reader.native.complete(model.draw(rng, **options))


def tilted_count(graph, weights, required, maximum, ordinary, eta, failure, rng):
    """Reduction to exact integer optimization and positive rational independent-set total.

    maximum(graph, integer_weights) returns the largest sum on a stable set.
    ordinary(graph, activities, relative, failure, rng) approximates the partition function.
    These two routines are explicit parameters on the larger graph class.
    """
    if not all(required):
        return 0
    multiplicity = {v: sum(v in C for C in required) for v in graph}
    if required and maximum(graph, multiplicity) < len(required):
        return 0
    if not graph:
        return 1
    low = prod(min(1, weights[v]) for v in graph)
    high = prod(1+weights[v] for v in graph)
    B = 1 << (int(4*high/(eta*low)).bit_length())
    activities = {v: weights[v]*B**multiplicity[v] for v in graph}
    estimate = F(ordinary(graph, activities, eta/4, failure, rng))/B**len(required)
    return max(low, min(high, estimate))


def condition(graph, required, v, take):
    keep = graph.nodes-{v}
    if take:
        keep -= graph[v].keys()
    rest = graph.subgraph(keep).copy()
    pending = tuple(C & keep for C in required if not (take and v in C))
    return rest, pending


class TiltShore(ConflictShore):
    def mass(self, count):
        return self.constant*count(self.graph, self.weights, self.required)

    def draw(self, count, rng):
        graph, needs = self.graph, self.required
        chosen = set()
        while graph:
            v = min(graph)
            arms = [condition(graph, needs, v, take) for take in (0, 1)]
            a, b = (count(g, self.weights, req) for g, req in arms)
            take = rational_index([a, self.weights[v]*b], rng)
            if take:
                chosen.add(v)
            graph, needs = arms[take]
        assert not needs
        return self.word(chosen, rng)


class ReceivedTiltReference(ReceivedMatchingReference):
    """Use supplied graph algorithms, on each induced graph of a recognized family."""
    shore_type = TiltShore

    def logical_draw(self, rng, *, maximum, ordinary, recognize, epsilon=F(1, 100)):
        epsilon = F(epsilon)
        if not 0 < epsilon < 1:
            raise ValueError("expected an accuracy in (0,1)")
        if not all(recognize(s.graph) for s in self.shores):
            raise ValueError("outside the supplied hereditary graph class")
        eta = epsilon/(64*(self.law.N+1))

        def count(graph, weights, required):
            return tilted_count(graph, weights, required, maximum, ordinary, eta, eta, rng)

        if all(not s.mass(count) for s in self.shores):
            raise EmptyShore("no stable set hits all required cliques on either shore")
        return self.choose_logical(rng, count)
