"""Fit a signed ternary edge CSP by matching, including the eight {0,2,3} degree tables."""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations

import networkx as nx


def cube_frame(mask, shift):
    return sum(((mask >> (x ^ shift)) & 1) << x for x in range(8))


@cache
def matching_tables():
    """Map each realized mask to four internal ports, internal edges and a ternary gauge."""
    catalogue = {}
    pairs = list(combinations(range(4), 2))
    for size in range(len(pairs)+1):
        for edges in combinations(pairs, size):
            # The external set has even size. Its complement must match inside the gadget.
            possible = {0} | {(1 << a) | (1 << b) for a, b in edges}
            if any(not set(e).intersection(f) for e, f in combinations(edges, 2)):
                possible.add(15)
            base = sum(int((15 ^ (x | (x.bit_count() % 2 << 3))) in possible) << x for x in range(8))
            for shift in range(8):
                catalogue.setdefault(cube_frame(base, shift), (edges, shift))
    return catalogue


SPECIAL = sum(1 << x for x in range(8) if x.bit_count() in (0, 2, 3))
SPECIAL_SHIFTS = {cube_frame(SPECIAL, g): g for g in range(8)}


def signed_tables(rows):
    holes = defaultdict(set)
    for row in rows:
        ordered = sorted(row, key=abs)
        scope = tuple(map(abs, ordered))
        if len(scope) != 3 or len(set(scope)) != 3 or not scope[0]:
            raise ValueError("expected a proper ternary source row")
        holes[scope].add(sum((v < 0) << i for i, v in enumerate(ordered)))
    return {scope: 255 ^ sum(1 << x for x in local) for scope, local in holes.items()}


@dataclass
class FactorNetwork:
    graph: nx.Graph
    required: set
    special: list
    wire: dict


def factor_network(tables):
    """Compile each sign at its own end of the wire. A free end can be left unmatched."""
    graph = nx.Graph()
    required = set()
    special = []
    ends = defaultdict(list)
    wire = {}

    def vertex(needed=True):
        v = len(graph)
        graph.add_node(v)
        if needed:
            required.add(v)
        return v

    for scope, mask in sorted(tables.items()):
        if len(scope) != 3 or len(set(scope)) != 3:
            raise ValueError("a source scope needs three distinct sites")
        if mask in matching_tables():
            edges, shift = matching_tables()[mask]
            ports = [vertex() for _ in range(4)]
            graph.add_edges_from((ports[a], ports[b]) for a, b in edges)
            graph.add_edge(ports[3], vertex(False))
        elif mask in SPECIAL_SHIFTS:
            shift = SPECIAL_SHIFTS[mask]
            center = vertex(False)
            special.append(center)
            ports = [center]*3
        else:
            raise ValueError("a ternary table fails the supported exchange condition")
        for i, v in enumerate(scope):
            ends[v].append((ports[i], shift >> i & 1))

    for v, terminals in sorted(ends.items()):
        if len(terminals) > 2:
            raise ValueError("a source variable occurs in more than two distinct scopes")
        left, flip = terminals[0]
        if len(terminals) == 1:
            neighbor = vertex(False)
            graph.add_edge(left, neighbor)
        else:
            right, other_flip = terminals[1]
            neighbor = vertex()
            path = [left, neighbor]
            if flip == other_flip:
                path.append(vertex())
            path.append(right)
            graph.add_edges_from(zip(path, path[1:]))
        wire[v] = (left, neighbor, flip)
    return FactorNetwork(graph, required, special, wire)


@dataclass
class Factor:
    score: int
    selected: set
    odd: frozenset


def fixed_parities(network, odd):
    """Require every special gadget covered, then maximize coverage of ordinary required sites."""
    base = network.graph
    graph = nx.Graph()
    graph.add_nodes_from(base)
    protected = set()
    port = {}
    for center in network.special:
        neighbors = sorted(base[center])
        if len(neighbors) != 3:
            raise ValueError("a special degree table needs three distinct wire neighbors")
        start = len(graph)
        ports = list(range(start, start+3))
        graph.add_nodes_from(ports)
        protected.update(ports)
        port.update({(center, n): p for n, p in zip(neighbors, ports)})
        if center not in odd:
            extra = len(graph)
            graph.add_node(extra)
            protected.add(extra)
            graph.add_edges_from(combinations(ports+[extra], 2))
    originals = {}
    for a, b in base.edges:
        u, v = port.get((a, b), a), port.get((b, a), b)
        graph.add_edge(u, v)
        originals[min(u, v), max(u, v)] = (a, b)
    top = len(network.required)+1
    for a, b, data in graph.edges(data=True):
        data["weight"] = top*((a in protected)+(b in protected)) + (a in network.required)+(b in network.required)
    matching = nx.max_weight_matching(graph)
    covered = {v for e in matching for v in e}
    if not protected <= covered:
        return None
    selected = set()
    for u, v in matching:
        key = min(u, v), max(u, v)
        if key in originals:
            a, b = originals[key]
            selected.add((min(a, b), max(a, b)))
    return Factor(len(network.required & covered), selected, frozenset(odd))


def best_factor(network):
    """Release special vertices in order using Theorem 5 of Shao and Živný (ISAAC 2023)."""
    best = fixed_parities(network, frozenset())
    calls = 1
    for i, u in enumerate(network.special):
        if best.score == len(network.required):
            break
        previous = best.odd
        for v in network.special[:i+1]:
            trial = fixed_parities(network, previous ^ {u, v})
            calls += 1
            if trial is not None and trial.score > best.score:
                best = trial
            if best.score == len(network.required):
                break
    return best, calls


def table_word(tables):
    if 0 in tables.values():
        return None
    network = factor_network(tables)
    factor, _ = best_factor(network)
    if factor.score < len(network.required):
        return None
    word = {v: int((min(a, b), max(a, b)) in factor.selected) ^ flip
            for v, (a, b, flip) in network.wire.items()}
    for scope, allowed in tables.items():
        x = sum(word[v] << i for i, v in enumerate(scope))
        if not (allowed >> x & 1):
            raise ArithmeticError("a decoded factor violates its displayed ternary table")
    return word


def edge_source_word(rows):
    return table_word(signed_tables(rows))
