"""Backtrace weighted planar signed pairs after acquiring a pivot frame from numbered SAT clauses."""

from collections import Counter, deque
from dataclasses import dataclass

import networkx as nx

from graphic_row_syndromes_on_signed_pivot_clauses import minimum_join
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from recovering_sat_rows_from_pivot_pair_rectangles import observations, rectangle_predictions


def factor_frame(by_pivot, by_pair, labels):
    """Recover the two gauges of a connected, consistent incidence labelling."""
    first = min(by_pivot)
    pivots = {first: 0}
    pairs = {}
    queue = deque([first])
    while queue:
        node = queue.popleft()
        pivot_node = node in by_pivot
        neighbors = by_pivot[node] if pivot_node else by_pair[node]
        source, target = (pivots, pairs) if pivot_node else (pairs, pivots)
        for neighbor in sorted(neighbors):
            key = (node, neighbor) if pivot_node else (neighbor, node)
            bit = source[node] ^ labels[key]
            if neighbor in target:
                if target[neighbor] != bit:
                    raise ValueError("inconsistent pivot and pair frame")
            else:
                target[neighbor] = bit
                queue.append(neighbor)
    if len(pivots) != len(by_pivot):
        raise ValueError("the pivot and pair incidence has multiple components")
    return pivots, pairs


class PairSurface:
    def __init__(self, pairs):
        self.edges = sorted(pairs)
        self.graph = nx.Graph()
        self.graph.add_edges_from(self.edges)
        planar, embedding = nx.check_planarity(self.graph)
        if not planar:
            raise ValueError("the received exterior pair graph is nonplanar")
        # Each connected component has its own outer face. Bridges border the same face twice.
        face = {}
        seen = set()
        number = 0
        for u in sorted(embedding):
            for v in embedding.neighbors_cw_order(u):
                if (u, v) not in seen:
                    ring = embedding.traverse_face(u, v, seen)
                    for a, b in zip(ring, ring[1:] + ring[:1]):
                        face[a, b] = number
                    number += 1
        self.dual = [(face[u, v], face[v, u]) for u, v in self.edges]

    def minimum(self, counts):
        """counts[e][i] is the multiplicity requesting endpoint XOR i."""
        rhs = [int(counts[e][1] > counts[e][0]) for e in self.edges]
        weights = [abs(counts[e][0] - counts[e][1]) for e in self.edges]
        errors = minimum_join(self.dual, rhs, weights)
        desired = {e: rhs[j] ^ (j in errors) for j, e in enumerate(self.edges)}
        bits = {}
        for start in sorted(self.graph):
            if start in bits:
                continue
            bits[start] = 0
            for u, v in nx.bfs_edges(self.graph, start):
                bits[v] = bits[u] ^ desired[tuple(sorted((u, v)))]
        if any(bits[a] ^ bits[b] != bit for (a, b), bit in desired.items()):
            raise ArithmeticError("the dual join did not clear each received face syndrome")
        price = sum(min(counts[e]) for e in self.edges) + sum(weights[j] for j in errors)
        if price != sum(counts[e][1 ^ bits[e[0]] ^ bits[e[1]]] for e in self.edges):
            raise ArithmeticError("the recovered exterior does not have the minimum signed price")
        return bits, price


def active_rows(rows, pivot_bits):
    return [(a, b) for p, a, b in rows if pivot_bits[abs(p)] == int(p < 0)]


def balance_components(bits, counts, active):
    """Optimize the worse orientation over the zero-cost component flips of this cut."""
    graph = nx.Graph()
    graph.add_nodes_from(bits)
    graph.add_edges_from(e for e, (zeros, ones) in counts.items() if zeros != ones)
    fields = Counter()
    for pair in active:
        for literal in pair:
            v = abs(literal)
            fields[v] += 1 - 2 * (bits[v] ^ int(literal < 0))
    pieces, fieldsums = [], []
    for component in nx.connected_components(graph):
        mass = sum(fields[v] for v in component)
        if mass:
            pieces.append(component)
            fieldsums.append(mass)
    total = sum(fieldsums)
    previous = {0: None}
    for index, mass in enumerate(fieldsums):
        for old in list(previous):
            new = old + mass
            if new not in previous:
                previous[new] = (old, index)
    chosen = min(previous, key=lambda value: (abs(total - 2 * value), abs(value)))
    adjusted = bits.copy()
    while chosen:
        chosen, index = previous[chosen]
        for v in pieces[index]:
            adjusted[v] ^= 1
    return adjusted


@dataclass
class PricedExterior:
    method: str
    gauge: int
    minimum: int
    bits: dict
    pivot_bits: dict


def priced_exteriors(rows, side=6):
    rows = tuple(rows)
    by_pivot, by_pair, received = observations(rows)
    labels = received
    try:
        pivots, pairs = factor_frame(by_pivot, by_pair, labels)
    except ValueError:
        labels, _, _ = rectangle_predictions(by_pivot, by_pair, received, side)
        pivots, pairs = factor_frame(by_pivot, by_pair, labels)
    changed = sum(labels[k] != value for k, value in received.items())
    surface = PairSurface(by_pair)
    results = []
    for gauge in (0, 1):
        z = {p: value ^ gauge for p, value in pivots.items()}
        repaired = {e: [0, 0] for e in by_pair}
        original = {e: [0, 0] for e in by_pair}
        active = {e: [0, 0] for e in by_pair}
        for e, star in by_pair.items():
            repaired[e][pairs[e] ^ gauge] = len(star)
            for p in star:
                original[e][received[p, e] ^ z[p]] += 1
        live = active_rows(rows, z)
        for a, b in live:
            e = tuple(sorted((abs(a), abs(b))))
            active[e][1 ^ int(a < 0) ^ int(b < 0)] += 1
        for method, counts in (("repaired", repaired), ("received", original), ("active", active)):
            bits, price = surface.minimum(counts)
            if method == "active":
                bits = balance_components(bits, counts, live)
            results.append(PricedExterior(method, gauge, price, bits, z))
    return changed, results


def planar_numbered_file(filename, side=6):
    """Select by the worse of the two actual optimized native scores on the received file."""
    wire = PackedNative(filename)
    changed, candidates = priced_exteriors(wire.raw.rows, side)
    outcomes = []
    for candidate in candidates:
        result = tuple(wire.word(candidate.bits, flip) for flip in (0, 1))
        costs = tuple(score for _, score in result)
        if candidate.method == "active" and sum(costs) > candidate.minimum:
            raise ArithmeticError("optimized physical completions exceed the active price")
        outcomes.append((max(costs), sum(costs), candidate, result))
    _, _, selected, words = min(outcomes, key=lambda entry: entry[:2])
    return changed, selected, words
