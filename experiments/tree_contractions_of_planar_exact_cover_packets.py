"""Tree certificates and exact cyclic contractions for weighted cubic exact-cover packets."""

from collections import defaultdict
from itertools import product
from math import prod

import networkx as nx

from projective_edge_bases_for_planar_packets import signed_padded_score, weighted_signed_quotient
from semantic_walsh_rank import solve_equations
from signed_degree_factor_prediction import UnsupportedPackets, signed_degree_list


class CubicTree:
    def __init__(self, graph, equalities):
        self.graph = graph.copy()
        self.equalities = set(equalities)
        if not nx.is_tree(graph) or not self.equalities or not (set(graph)-self.equalities):
            raise ValueError("expected a tree with both packet types")
        if any(graph.degree(v) > 3 for v in graph) or any(
                (v in self.equalities) == (w in self.equalities) for v, w in graph.edges):
            raise ValueError("expected a subcubic bipartite incidence tree")
        self.edges = list(graph.edges)
        self.ports = {v: [] for v in graph}
        for e, (v, w) in enumerate(self.edges):
            self.ports[v].append((e, w))
            self.ports[w].append((e, v))
        next_id = len(self.edges)
        for v, ports in self.ports.items():
            for _ in range(3-len(ports)):
                ports.append((next_id, None))
                next_id += 1
        self.arity = next_id-len(self.edges)

    def parity_cover(self):
        """Return fully internal exact-one sites covering each equality an odd number of times."""
        full = [v for v in self.graph if v not in self.equalities and self.graph.degree(v) == 3]
        columns = {v: 1 << j for j, v in enumerate(full)}
        equations = [(sum(columns.get(w, 0) for w in self.graph[v]), 1) for v in self.equalities]
        solved = solve_equations(equations, len(full))
        if solved is None:
            return None
        word, _ = solved
        return {v for j, v in enumerate(full) if word >> j & 1}

    def equality_minor(self):
        """Construct two extending boundary words and their common pinning in linear time."""
        root = next(iter(self.equalities))
        stack = [(root, None, 0, 1)]
        words = [0, 0]
        while stack:
            v, parent, a, b = stack.pop()
            children = [item for item in self.ports[v] if item[0] != parent]
            for j, (wire, w) in enumerate(children):
                if v in self.equalities:
                    pair = (a, b)
                else:
                    pair = (1-a, 1-b) if j == 0 else (0, 0)
                if w is None:
                    pos = wire-len(self.edges)
                    for i, bit in enumerate(pair):
                        words[i] |= bit << pos
                else:
                    stack.append((w, wire, *pair))
        pins = ((1 << self.arity)-1) ^ (words[0] ^ words[1])
        return pins, tuple(words)

    def table(self, weights, prime):
        """Direct enumeration for finite controls; each boundary word extends at most once."""
        table = {}
        equalities = sorted(self.equalities)
        for bits in product((0, 1), repeat=len(equalities)):
            chosen = dict(zip(equalities, bits))
            value, fixed = 1, 0
            for e, (v, w) in enumerate(self.edges):
                value = value*weights[e][chosen[v if v in chosen else w]] % prime
            for v in equalities:
                for wire, w in self.ports[v]:
                    if w is None:
                        fixed |= chosen[v] << (wire-len(self.edges))
            choices = []
            for v in self.graph.nodes-self.equalities:
                needed = 1-sum(chosen[w] for w in self.graph[v])
                outward = [1 << (wire-len(self.edges)) for wire, w in self.ports[v] if w is None]
                if needed == 0:
                    choices.append([0])
                elif needed == 1 and outward:
                    choices.append(outward)
                else:
                    break
            else:
                for terms in product(*choices):
                    word = fixed+sum(terms)
                    assert word not in table
                    if value:
                        table[word] = value
        return table


def positive_incidence(packets, pairs):
    """Use the unique exact-one polarity at each clause to normalize its three incidences."""
    ends = defaultdict(list)
    local = []
    for scope, forbidden in packets.items():
        flips, degrees = signed_degree_list(scope, forbidden)
        if len(scope) != 3 or degrees not in ((1,), (0, 3)):
            raise UnsupportedPackets("expected cubic equality and exact-one packets")
        v = len(local)
        local.append((scope, forbidden, degrees))
        for name, flip in zip(scope, flips):
            ends[name].append((v, flip))
    graph, normalized, gauges = nx.Graph(), {}, {}
    sets = {v for v, (_, _, ds) in enumerate(local) if ds == (0, 3)}
    for name, uses in ends.items():
        if len(uses) != 2:
            raise UnsupportedPackets("each used name must join two packets")
        (v, fv), (w, fw) = uses
        if (v in sets) == (w in sets) or graph.has_edge(v, w):
            raise UnsupportedPackets("expected a simple bipartite incidence graph")
        flip = fw if v in sets else fv
        gauges[name] = flip
        normalized[name] = pairs[name][flip], pairs[name][1 ^ flip]
        graph.add_edge(v, w, name=name)
    for v in sets:
        scope, forbidden, _ = local[v]
        if tuple(gauges[x] for x in scope) in forbidden:
            raise UnsupportedPackets("clause polarities do not agree on a positive set convention")
    return graph, sets, normalized


def cyclic_core_score(rows, names, weights, prime):
    """Find six-set pieces with two exposed incidences, then contract their exact diagonal tables."""
    packets, pairs, scale = weighted_signed_quotient(rows, names, weights, prime)
    if packets is None:
        return 0
    graph, sets, activity = positive_incidence(packets, pairs)
    if not graph or not nx.is_connected(graph) or nx.has_bridges(graph):
        raise UnsupportedPackets("expected a connected bridgeless cyclic incidence network")
    cut = set()
    for e in graph.edges:
        reduced = graph.copy()
        reduced.remove_edge(*e)
        partners = list(nx.bridges(reduced))
        if partners:
            cut.add(tuple(sorted(e)))
            cut.update(tuple(sorted(f)) for f in partners)
    pieces = graph.copy()
    pieces.remove_edges_from(cut)
    products = [1, 1]
    for v, w in cut:
        pair = activity[graph[v][w]["name"]]
        for b in (0, 1):
            products[b] = products[b]*pair[b] % prime
    for component in nx.connected_components(pieces):
        local_sets = sorted(sets & component)
        clauses = sorted(component-sets)
        crossing = list(nx.edge_boundary(graph, component))
        if len(local_sets) != 6 or len(clauses) != 6 or len(crossing) != 2:
            raise UnsupportedPackets("expected a six-set, six-clause piece with two boundary wires")
        outward = [a for a, _ in crossing if a in sets]
        if len(outward) != 1:
            raise UnsupportedPackets("one wire must leave a set and the other a clause")
        outgoing, = outward
        values = [0, 0]
        for bits in product((0, 1), repeat=len(local_sets)):
            chosen = dict(zip(local_sets, bits))
            b = chosen[outgoing]
            if any(sum(chosen.get(v, b) for v in graph[w]) != 1 for w in clauses):
                continue
            term = prod(activity[graph[v][w]["name"]][chosen[v]]
                        for v in local_sets for w in graph[v] if w in component)
            values[b] = (values[b]+term) % prime
        for b in (0, 1):
            products[b] = products[b]*values[b] % prime
    for name in pairs.keys()-activity.keys():
        scale = scale*sum(pairs[name]) % prime
    return scale*sum(products) % prime


def cyclic_padded_score(rows, weights, prime):
    return signed_padded_score(rows, weights, prime, cyclic_core_score)
