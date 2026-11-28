"""Winding certificates after summing one named edge of two signed five-row scopes."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, prod
from random import SystemRandom

import networkx as nx

from perfect_fano_winding import exact_boundary, exact_choice, integer_weights
from thermal_fano_released_ports import TableLaw
from winding_at_signed_five_row_junctions import (
    BITS, COLD, TRIPLES, balanced_tables, complete_source_word, signed_groups, thermal_table,
)


@cache
def complementary_rows(arity):
    """One complete graph of complementary pairs per pin or full parity sector."""
    if not 0 <= arity <= 4:
        raise ValueError("the local feasibility test supports at most four bits")
    rows = []
    full = (1 << arity) - 1
    for mask in range(1, full + 1):
        if mask.bit_count() < 3:
            continue
        sectors = defaultdict(list)
        for word in range(1 << arity):
            if word < (word ^ mask):
                sector = word.bit_count() % 2 if mask.bit_count() == 4 else word & (full ^ mask)
                sectors[sector].append(word)
        rows.extend((mask, tuple(words)) for words in sectors.values())
    return tuple(rows)


def winding_products(values):
    arity = len(values).bit_length() - 1
    if len(values) != 1 << arity:
        raise ValueError("expected a complete Boolean table")
    for mask, words in complementary_rows(arity):
        yield tuple(values[w] * values[w ^ mask] for w in words)


def windable(values):
    return all(2 * max(row) <= sum(row) for row in winding_products(values))


def polygon_edges(degrees):
    """Twice the edge weights of a rational solution of the four degree equations."""
    total = sum(degrees)
    if len(degrees) != 4 or min(degrees) < 0 or 2 * max(degrees) > total:
        raise ValueError("the complementary products have no nonnegative edge decomposition")
    ends = [0]
    for degree in degrees:
        ends.append(ends[-1] + 2 * degree)
    edges = {}
    for i in range(4):
        for j in range(i + 1, 4):
            edges[i, j] = sum(
                max(0, min(ends[i + 1], ends[j + 1] + shift) - max(ends[i], ends[j] + shift))
                for shift in (-total, total)
            )
    return edges


def as_index(bits):
    result = 0
    for bit in bits:
        result = 2 * result + bit
    return result


@cache
def native_signature(counts, hs):
    """Primitive local integer signature and its exact, assignment-independent scale."""
    native = integer_weights(hs)
    entries = tuple(prod(native[(corner ^ word).bit_count()] ** k
                         for corner, k in enumerate(counts) if k) for word in range(8))
    common = gcd(*entries)
    return tuple(value // common for value in entries), common * (hs[0] / native[0]) ** sum(counts)


def restrict(scope, values, pins):
    external = tuple(v for v in scope if v not in pins)
    entries = {}
    for bits in product(BITS, repeat=len(external)):
        word = dict(zip(external, bits))
        index = as_index(pins[v] if v in pins else word[v] for v in scope)
        entries[bits] = values[index]
    return external, entries


@dataclass
class JoinedPair:
    site: int
    external: tuple
    terms: dict

    def factor(self):
        return self.external, {bits: sum(weights) for bits, weights in self.terms.items()}

    def draw(self, word, rng):
        key = tuple(word[v] for v in self.external)
        return exact_choice(BITS, self.terms[key], rng)


def join(site, ends, signatures, pins):
    left, right = ends
    if set(left) & set(right) != {site}:
        raise ValueError("a matched pair must share exactly its named internal bit")
    external = tuple(sorted((set(left) | set(right)) - {site} - pins.keys()))
    terms = {}
    for bits in product(BITS, repeat=len(external)):
        word = pins | dict(zip(external, bits))
        weights = []
        for z in BITS:
            word[site] = z
            weights.append(prod(signatures[scope][as_index(word[v] for v in scope)]
                                for scope in ends) if site not in pins or pins[site] == z else 0)
        terms[bits] = tuple(weights)
    return JoinedPair(site, external, terms)


class PairedWindingJunctions:
    """Use a supplied disjoint set of shared bits, or find one covering every failed scope."""

    def __init__(self, clauses, decorated=False, matching=None, pins=None, t=COLD):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated, self.t = decorated, F(t)
        if not self.clauses or not 0 < self.t < 1:
            raise ValueError("expected a nonempty source and positive activity below one")
        groups = signed_groups(self.clauses)
        incidences = defaultdict(list)
        for scope in groups:
            for v in scope:
                incidences[v].append(scope)
        if any(len(ends) > 2 for ends in incidences.values()):
            raise ValueError("a source bit occurs in more than two distinct scopes")
        self.names = set(incidences)
        self.pins = dict(pins or {})
        if not self.pins.keys() <= self.names or any(b not in BITS for b in self.pins.values()):
            raise ValueError("expected Boolean pins on named source bits")
        hs = thermal_table(decorated, self.t)
        signatures, scales = {}, []
        for scope, counts in groups.items():
            values, scale = native_signature(tuple(counts[x] for x in TRIPLES), hs)
            signatures[scope] = values
            scales.append(scale)
        singles = {scope: restrict(scope, values, self.pins) for scope, values in signatures.items()}
        bad = {scope for scope, (_, entries) in singles.items() if not windable(tuple(entries.values()))}
        candidates = {}
        supplied = matching is not None
        requested = tuple(matching) if supplied else tuple(incidences)
        if supplied and len(set(requested)) != len(requested):
            raise ValueError("each internal bit must be listed only once")
        graph = nx.Graph()
        for site in requested:
            ends = incidences.get(site, ())
            if len(ends) != 2 or len(set(ends[0]) & set(ends[1])) != 1:
                if supplied:
                    raise ValueError("each matching bit must join two singly overlapping scopes")
                continue
            covered = sum(scope in bad for scope in ends)
            if not supplied and not covered:
                continue
            pair = join(site, ends, signatures, self.pins)
            _, entries = pair.factor()
            if windable(tuple(entries.values())):
                candidates[site] = pair
                graph.add_edge(*ends, weight=covered, site=site)
            elif supplied:
                raise ValueError("a contracted table fails a complementary-product inequality")
        if not supplied:
            selected = nx.max_weight_matching(graph)
            requested = tuple(sorted(graph.edges[a, b]["site"] for a, b in selected))
        matched_scopes = [scope for v in requested for scope in incidences[v]]
        if len(set(matched_scopes)) != len(matched_scopes) or not bad <= set(matched_scopes):
            raise ValueError("the matching must be disjoint and cover every failing scope")
        self.pairs = tuple(candidates[v] for v in requested)
        self.matching = tuple(requested)
        covered_scopes = set(matched_scopes)
        tables = [table for scope, table in singles.items() if scope not in covered_scopes]
        tables.extend(pair.factor() for pair in self.pairs)
        primitive, factor_scale, self.flip_bits = balanced_tables(tables)
        self.scale = prod(scales) * factor_scale
        n = len(self.names - self.pins.keys() - set(requested))
        g = max(1, (self.flip_bits + 2) // 3)
        energy = (2 * n * self.flip_bits + g - 1) // g
        self.boundary = TableLaw(primitive, {}, F(1, 1 << g), energy)

    def relative_partition(self, epsilon, failure, rng=None):
        bound = self.boundary.relative_partition(epsilon, failure, rng)
        return (1 << (len(self.clauses) + 1)) * self.scale * bound

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        word = self.pins | exact_boundary(self.boundary, rng)
        for pair in self.pairs:
            word[pair.site] = pair.draw(word, rng)
        return complete_source_word(self.clauses, self.decorated, self.t, word, rng)
