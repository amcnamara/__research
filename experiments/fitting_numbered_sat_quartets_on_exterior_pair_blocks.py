"""Fit measured signed quartets on the blocks of the received within-row pair graph."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction

import networkx as nx

from css_regular_recognition import linear_solve
from direct_native_costs_on_pooled_numbered_sat_stars import native_piece_menu
from fractional_pieces_on_contaminated_numbered_sat_quotients import (
    first_hit_partition, fit_fractional_quartets, fractional_packing,
)
from measured_cuts_on_the_numbered_folded_sat_quotient import fit_measured_cuts
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair
from replaying_cut_orientations_on_the_numbered_folded_quotient import quartet_loss
from weak_starts_from_the_signed_pivot_pair_quotient import minimum_block


class PairBlocks:
    """Independent relative exterior coordinates, with a separate reference in each block."""

    def __init__(self, edges):
        self.graph = nx.Graph()
        self.graph.add_edges_from(edges)
        if not self.graph or nx.number_of_selfloops(self.graph):
            raise ValueError("expected nonempty pairs of distinct exterior names")
        self.sites = []
        self.bits = []
        self.edge_block = {}
        self.edge_bits = {}
        next_bit = 0
        parts = [sorted(tuple(sorted(e)) for e in block) for block in nx.biconnected_component_edges(self.graph)]
        for i, edges_in_block in enumerate(sorted(parts)):
            sites = sorted({v for edge in edges_in_block for v in edge})
            coords = dict(zip(sites[1:], range(next_bit, next_bit+len(sites)-1), strict=True))
            next_bit += len(coords)
            self.sites.append(tuple(sites))
            self.bits.append(tuple(coords.values()))
            for edge in edges_in_block:
                self.edge_block[edge] = i
                self.edge_bits[edge] = tuple(coords[v] for v in edge if v in coords)
        self.components = tuple(frozenset(c) for c in nx.connected_components(self.graph))
        if next_bit != len(self.graph)-len(self.components):
            raise ArithmeticError("pair coordinates have the wrong dimension")

    def project(self, quartet):
        a, b, c, d = sorted(quartet)
        if len({a, b, c, d}) != 4:
            raise ValueError("a measured quartet must have four distinct types")
        for e, f in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            if e in self.edge_block and f in self.edge_block:
                blocks = tuple(sorted({self.edge_block[e], self.edge_block[f]}))
                bits = tuple(sorted(set(self.edge_bits[e]) ^ set(self.edge_bits[f])))
                return blocks, bits
        raise ValueError("the quartet has no pairing from the received rows")

    def lift(self, relative):
        word = {}
        for component in self.components:
            start = min(component)
            word[start] = 0
            for a, b in nx.bfs_edges(self.graph, start):
                edge = tuple(sorted((a, b)))
                word[b] = word[a] ^ (sum(relative.get(v, 0) for v in self.edge_bits[edge]) % 2)
        if any(word[a] ^ word[b] != sum(relative.get(v, 0) for v in bits) % 2
               for (a, b), bits in self.edge_bits.items()):
            raise ArithmeticError("relative edge parities failed their articulation backtrace")
        return word


@dataclass
class BundleFit:
    word: dict
    pieces: tuple  # Articulation blocks overlap physically. Release all raw sites for final pricing.
    cut_weight: int
    excluded_weight: int
    measured_loss: int
    internal_loss: int
    expected_cut: Fraction
    unary_weight: int
    binary_weight: int
    settled_weight: int
    packed_weight: Fraction
    block_bits: tuple
    part_bits: tuple


def settle_consistent_components(buckets):
    """Attain each signed row's lower bound on components where all strict preferences agree."""
    graph = nx.Graph()
    graph.add_nodes_from(i for outer in buckets for i in outer)
    graph.add_edges_from(outer for outer in buckets if len(outer) == 2)
    owner = {i: j for j, part in enumerate(nx.connected_components(graph)) for i in part}
    components = defaultdict(list)
    for outer in buckets:
        components[owner[outer[0]]].append(outer)
    relative_word = {}
    weight = cost = 0
    for component in components.values():
        table = defaultdict(Counter)
        for outer in component:
            for bits, targets in buckets[outer]:
                table[bits].update(targets)
        names = sorted({v for bits in table for v in bits})
        position = {v:i for i,v in enumerate(names)}
        word = linear_solve((sum(1 << position[v] for v in bits), int(targets[1] > targets[0]))
                            for bits, targets in table.items() if targets[0] != targets[1])
        if word is not None:
            relative_word.update((v, (word >> i) & 1) for v,i in position.items())
            weight += sum(t.total() for t in table.values())
            cost += sum(min(t[0], t[1]) for t in table.values())
            for outer in component:
                del buckets[outer]
    return relative_word, weight, cost


def fit_bundle_quartets(counts, edges, limit, *, tolerance=Fraction(1, 1024), settle=True):
    if type(limit) is not int or limit < 1 or not counts:
        raise ValueError("expected a positive raw-bit cap and a nonempty signed table")
    blocks = PairBlocks(edges)
    size = tuple(map(len, blocks.bits))
    buckets = defaultdict(list)
    for scope, targets in counts.items():
        weight = sum(targets.values())
        if weight <= 0 or any(b not in (0, 1) or type(w) is not int or w < 0 for b, w in targets.items()):
            raise ValueError("expected positive signed quartet mass")
        outer, relative = blocks.project(scope)
        buckets[outer].append((relative, targets))

    relative_word, settled, internal = settle_consistent_components(buckets) if settle else ({}, 0, 0)
    masses = {}
    excluded = 0
    for outer in tuple(buckets):
        weight = sum(sum(targets.values()) for _, targets in buckets[outer])
        if any(size[i] > limit for i in outer):
            excluded += weight
            del buckets[outer]
        else:
            masses[outer] = weight
    binary = {e: w for e, w in masses.items() if len(e) == 2}
    pieces = []
    expected = packed = Fraction()
    if binary:
        values, starts = native_piece_menu(binary, limit)
        values = {s: w for s, w in values.items() if sum(size[i] for i in s) <= limit}
        starts = [[s for s in start if s in values] for start in starts]
        packing = fractional_packing(binary, values, starts, tolerance=tolerance, arity=2)
        parts, expected = first_hit_partition(binary, packing)
        pieces.extend(parts)
        packed = packing.preserved
    placed = {i for part in pieces for i in part}
    active = {i for outer in masses for i in outer}
    pieces.extend(frozenset((i,)) for i in sorted(active-placed))
    owner = {i: j for j, part in enumerate(pieces) for i in part}
    tables = [defaultdict(Counter) for _ in pieces]
    cut = 0
    for outer, records in buckets.items():
        j = owner[outer[0]]
        if any(owner[i] != j for i in outer):
            cut += masses[outer]
        else:
            for relative, targets in records:
                tables[j][relative].update(targets)
    part_bits = []
    for part, table in zip(pieces, tables, strict=True):
        bits = tuple(v for i in part for v in blocks.bits[i])
        if len(bits) > limit:
            raise ArithmeticError("an expanded piece exceeds its raw-bit cap")
        part_bits.append(len(bits))
        if table:
            assignment, cost = minimum_block(bits, table)
            relative_word.update(assignment)
            internal += cost
    word = blocks.lift(relative_word)
    measured = quartet_loss(counts, word)
    if cut > expected or not internal <= measured <= internal+cut+excluded:
        raise ArithmeticError("the returned physical word violates its quartet cut certificate")
    return BundleFit(word, (), cut, excluded, measured, internal, expected,
                     sum(w for e, w in masses.items() if len(e) == 1), sum(binary.values()), settled,
                     packed, size, tuple(part_bits))


def numbered_bundle_pair(printed, *, state_power=3, include_previous=True):
    """Minimize the larger literal loss over the constant, cyclic and full-bank candidates."""
    def candidates(counts, limit, stars, coordinates, all_pairs):
        if all_pairs:
            edges = {tuple(sorted((coordinates[abs(a)][0], coordinates[abs(b)][0])))
                     for star in stars.values() for _, a, b in star}
            yield "full signed pair blocks", fit_bundle_quartets(counts, edges, max(4, limit))
        if include_previous:
            model = "full banks" if all_pairs else "cyclic marks"
            yield "measured balls on "+model, fit_measured_cuts(counts, max(4, limit))
            yield "fractional pieces on "+model, fit_fractional_quartets(counts, max(4, limit))[0]

    return verified_ordered_cut_pair(printed, state_power=state_power, bank_fits=candidates, larger_loss_first=True)
