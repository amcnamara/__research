"""Sample measured SAT exteriors from partial matchings with mandatory vertices."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import factorial

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, MatchComponent, ReceivedMatchingReference,
    port_tables, rational_index, remove_forced,
)


def signed_resources(tables):
    """Read the available places from conflicts of signed values, including required triangles."""
    conflicts = nx.Graph()
    requests = []
    for table in tables:
        d = len(table.roots)
        if d < 2:
            continue
        if len(table.words) != 3 or any(len(w) != 1 for w in table.words.values()):
            raise ValueError("expected three distinct joint keys on a shared service")
        if d == 2:
            bad, = set(product((0, 1), repeat=2)) - table.words.keys()
            conflicts.add_edge(*zip(table.roots, bad, strict=True))
        elif d == 3:
            base = tuple(int(sum(col) >= 2) for col in zip(*table.words, strict=True))
            if any(sum(x != y for x, y in zip(key, base, strict=True)) != 1 for key in table.words):
                raise ValueError("the triple is not a signed exact-one row")
            triangle = frozenset((r, b ^ 1) for r, b in zip(table.roots, base, strict=True))
            conflicts.add_edges_from(combinations(sorted(triangle), 2))
            requests.append(triangle)
        else:
            raise ValueError("more than three service ports")
    cliques, at, seen = {}, defaultdict(list), {}
    for u, v in conflicts.edges:
        group = frozenset({u, v} | (conflicts[u].keys() & conflicts[v].keys()))
        if group not in cliques:
            if any(not conflicts.has_edge(a, b) for a, b in combinations(group, 2)):
                raise ValueError("two conflicts on a pair do not give a single clique")
            i = cliques[group] = len(cliques)
            for r, bit in sorted(group):
                at[r].append((i, bit))
        seen[frozenset((u, v))] = cliques[group]
    allowed = {i: group for group, i in cliques.items()}
    mandatory = set()
    for triangle in requests:
        u, v, _ = sorted(triangle)
        i = seen[frozenset((u, v))]
        allowed[i] &= triangle
        mandatory.add(i)
    return at, allowed, mandatory


def size_layers(graph, ports, required):
    """Friedland–Levy padding. Omit dummy edges at vertices that must be covered."""
    if not nx.is_bipartite(graph):
        raise ValueError("the recovered resource graph is nonbipartite")
    colors = nx.bipartite.color(graph)
    left = [v for v in graph if colors[v]]
    right = [v for v in graph if not colors[v]]
    m, n = len(left), len(right)
    loc = {v: j for side in (left, right) for j, v in enumerate(side)}
    for k in range(min(m, n)+1):
        size = m+n-k
        padded = nx.Graph()
        padded.add_nodes_from(range(2*size))
        edges = []
        for u, v, tag, w in ports:
            if not colors[u]:
                u, v = v, u
            edges.append((loc[u], size+loc[v], tag, w))
        edges.extend((i, size+j, None, 1) for i, u in enumerate(left)
                     if u not in required for j in range(n, size))
        edges.extend((i, size+j, None, 1) for j, v in enumerate(right)
                     if v not in required for i in range(m, size))
        padded.add_edges_from((u, v) for u, v, _, _ in edges)
        try:
            layer = MatchComponent(padded, edges)
        except EmptyShore:
            continue
        yield k, layer, layer.scale * factorial(m-k) * factorial(n-k)


class MonomerShore:
    def __init__(self, law, old, logical):
        size, tables = port_tables(law, old, logical)
        fixed, tables = remove_forced(tables)
        self.old, self.n = old, law.n
        self._build({r for r in range(size) if r not in fixed}, tables)

    def _build(self, roots, tables):
        self.tables = tables
        at, allowed, self.required = signed_resources(tables)
        self.constant = 1
        unary = {r: [1, 1] for r in roots}
        for table in tables:
            if not table.roots:
                self.constant *= len(table.words[()])
            elif len(table.roots) == 1:
                for bit in (0, 1):
                    unary[table.roots[0]][bit] *= len(table.words[(bit,)])
        self.free, self.empty = {}, {}
        self.graph = nx.Graph()
        self.graph.add_nodes_from(allowed)
        self.ports = []
        for r in sorted(roots):
            links = at[r]
            if not links:
                self.free[r] = unary[r]
                self.constant *= sum(unary[r])
                continue
            if len(links) > 2:
                raise ValueError("one choice touches more than two resource cliques")
            u, a = links[0]
            if len(links) == 2 and links[1][1] != a:
                # Opposite signs occupy exactly one endpoint. A new vertex enforces the choice.
                v = len(self.graph)
                self.graph.add_node(v)
                self.required.add(v)
                for j, b in links:
                    if (r, b) in allowed[j]:
                        self.ports.append((j, v, (r, b), unary[r][b]))
            else:
                self.empty[r] = a ^ 1
                self.constant *= unary[r][a ^ 1]
                if not all((r, a) in allowed[j] for j, _ in links):
                    continue
                v = links[1][0] if len(links) == 2 else len(self.graph)
                self.graph.add_node(v)
                weight = Fraction(unary[r][a], unary[r][a ^ 1])
                self.ports.append((u, v, (r, a), weight))
        self.graph.add_edges_from((u, v) for u, v, _, _ in self.ports)
        self.layers = list(size_layers(self.graph, self.ports, self.required))
        if not self.layers:
            raise EmptyShore("no matching saturates all required vertices")

    def masses(self, count):
        return {k: Fraction(self.constant * count(layer.matrix), denominator)
                for k, layer, denominator in self.layers}

    def mass(self, count):
        return sum(self.masses(count).values())

    def draw(self, count, rng):
        chosen = rational_index(self.masses(count).values(), rng)
        values = self.empty.copy()
        for r, weights in self.free.items():
            values[r] = draw_index(weights, rng)
        for tag in self.layers[chosen][1].draw(count, rng):
            if tag is not None:
                r, bit = tag
                values[r] = bit
        word = self.old
        for j, table in enumerate(self.tables):
            key = tuple(values[r] for r in table.roots)
            word |= rng.choice(table.words[key]) << (self.n+12*j)
        return word


class ReceivedMonomerReference(ReceivedMatchingReference):
    """Use the original ground/thermal race and the exact named lift."""
    shore_type = MonomerShore


def draw_numbered_monomers(printed, pins, observations, rng, **options):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedMonomerReference(reader, pins, observations)
    return reader.native.complete(model.draw(rng, **options))
