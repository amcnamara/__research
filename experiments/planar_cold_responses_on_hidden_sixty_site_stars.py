"""Exact cold parity on planar quotients of received unsigned masks and signed prefix rows."""

from collections import defaultdict
from fractions import Fraction
from itertools import repeat
from math import comb

import networkx as nx

from cold_parity_prefixes_on_hidden_signed_ladders import (
    complete_bundle_edges, native_bundle_preimage, restricted_scope_kinds,
)
from planar_face_spin_weights import planar_spin_mass
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def pair(u, v):
    return (u, v) if u < v else (v, u)


class PlanePairLaw:
    """Integer factors at the two edge parities of an observed planar spin graph."""

    def __init__(self, edges, signed_records, weight=Fraction(1, 256), vertices=(), *, row_weights=None):
        weight = Fraction(weight)
        if not 0 < weight <= 1:
            raise ValueError("the row weight must be positive and at most one")
        self.graph = nx.Graph()
        self.graph.add_nodes_from(vertices)
        self.graph.add_edges_from(edges)
        if nx.number_of_selfloops(self.graph) or not nx.check_planarity(self.graph)[0]:
            raise ValueError("distinct endpoints and a planar pair graph are required")
        self.factors = {pair(a, b): [1, 1] for a, b in self.graph.edges}
        if row_weights is None:
            weighted_records = zip(signed_records, repeat(weight))
        else:
            weighted_records = zip(signed_records, map(Fraction, row_weights), strict=True)
        for (edge, sign), row_weight in weighted_records:
            if sign not in (0, 1):
                raise ValueError("a signed row has a Boolean target")
            if not 0 < row_weight <= 1:
                raise ValueError("each tuned row weight must be positive and at most one")
            factor = self.factors[pair(*edge)]
            factor[sign] *= row_weight.denominator
            factor[1 ^ sign] *= row_weight.numerator

    def mass(self, pins=None, *, marked_edges=(), marker=1):
        """Contract the pinned edge parities before the signed plane Pfaffian."""
        pins = {} if pins is None else pins
        fixed = nx.Graph()
        fixed.add_nodes_from(self.graph)
        for (u, v), value in pins.items():
            if pair(u, v) not in self.factors or value not in (0, 1):
                raise ValueError("a pin must be a received edge and a bit")
            fixed.add_edge(u, v, bit=value)
        root, offset = {}, {}
        for v in fixed:
            if v in root:
                continue
            root[v], offset[v] = v, 0
            for a, b in nx.bfs_edges(fixed, v):
                root[b], offset[b] = v, offset[a] ^ fixed[a][b]["bit"]
        if any(offset[a] ^ offset[b] != value for (a, b), value in pins.items()):
            return 0
        marked_edges = set(marked_edges)
        product = 1
        reduced = defaultdict(lambda: [1, 1])
        for (a, b), table in self.factors.items():
            if (a, b) in marked_edges:
                table = (table[0], table[1]*marker)
            shift = offset[a] ^ offset[b]
            if root[a] == root[b]:
                product *= table[shift]
            else:
                entry = reduced[pair(root[a], root[b])]
                entry[0] *= table[shift]
                entry[1] *= table[1 ^ shift]
        tables = []
        for edge, (even, odd) in reduced.items():
            if even == odd:
                product *= even
            else:
                tables.append((edge, (even, odd, odd, even)))
        answer = product * planar_spin_mass(set(root.values()), tables)
        if answer.denominator != 1:
            raise ArithmeticError("integer edge factors must have integral spin mass")
        return answer.numerator

    def character_mass(self, terminals, pins=None):
        """Unnormalized spin character with optional edge pins and nonnegative evaluations."""
        odd = set(terminals)
        if not odd <= self.graph.nodes:
            raise ValueError("a marked character must use known spins")
        path = []
        for component in nx.connected_components(self.graph):
            if len(odd & component) % 2:
                return 0
            if not odd & component:
                continue
            start = min(odd & component)
            for a, b in reversed(list(nx.bfs_edges(self.graph, start))):
                if b in odd:
                    odd.remove(b)
                    odd.symmetric_difference_update((a,))
                    path.append(pair(a, b))
        size = len(path)
        return sum((-1)**j * comb(size+1, j+1) * self.mass(pins, marked_edges=path, marker=j)
                   for j in range(size+1))

    def marginal(self, marked):
        marked = tuple(marked)
        total = self.mass()
        if len(marked) == 2 and self.graph.has_edge(*marked):
            return Fraction(self.mass({pair(*marked): 1}), total)
        return Fraction(total - self.character_mass(marked), 2*total)

    def sample(self, rng):
        values, pins = {}, {}
        total = self.mass()
        for v in self.graph:
            if v in values:
                continue
            values[v] = rng.randrange(2)
            for a, b in nx.bfs_edges(self.graph, v):
                edge = pair(a, b)
                with_one = self.mass(pins | {edge: 1})
                bit = int(rng.randrange(total) < with_one)
                total = with_one if bit else total - with_one
                pins[edge] = bit
                values[b] = values[a] ^ bit
        return values


def planar_omitted_probability(records, marked, weight=Fraction(1, 256)):
    """Return the unsigned response from the prefix and mark, or None outside the chart."""
    _, scopes = restricted_scope_kinds([mask for mask, _ in records] + [marked])
    if any(len(e) not in (1, 2) for e in scopes[:-1]):
        return None
    # A free reference spin converts every unary parity to a pair and doubles all counts.
    edges = [(-1, e[0]) if len(e) == 1 else tuple(e) for e in scopes[:-1]]
    terminals = list(scopes[-1])
    if len(terminals) % 2:
        terminals.append(-1)
    if not nx.check_planarity(nx.Graph(edges))[0]:
        return None
    signs = [(e, rhs) for e, (_, rhs) in zip(edges, records, strict=True)]
    return PlanePairLaw(edges, signs, weight, vertices=terminals).marginal(terminals)


class NativePlanePairs:
    def __init__(self, printed):
        self.printed = printed
        self.rows, self.kind, self.mapping = recover_printed_junctions(printed)
        self.checks = SignedFourChecks(self.rows)
        self.bundles, self.edges = complete_bundle_edges(self.checks)
        self.target = odd_target(self.rows, self.checks.pivots)

    def law(self, active, weight=Fraction(1, 256)):
        signed = [(self.edges[i], (self.target >> i) & 1) for i in active]
        return PlanePairLaw([edge for edge, _ in signed], signed, weight, range(len(self.bundles)))

    def word(self, spins):
        result = native_bundle_preimage(self.checks, self.bundles, self.edges, spins)
        if result is None:
            return None
        loss, raw = result
        if any(sum(1 ^ raw[v] for v in sites) % 2 != spins[j] for j, sites in enumerate(self.bundles)):
            raise ArithmeticError("the physical exterior changed a sampled bundle parity")
        return loss, _physical_word(self.printed, self.rows, self.kind, self.mapping, raw, loss)
