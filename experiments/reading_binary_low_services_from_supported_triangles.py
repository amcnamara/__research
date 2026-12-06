"""Read the three variable signs of a clause from one frustrated exterior triangle."""

from collections import Counter
from dataclasses import dataclass
from itertools import product

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource
from direct_native_costs_on_pooled_numbered_sat_stars import pool_stars
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def read_triangle_clauses(factors):
    pairs = nx.Graph()
    for (selector, a, b), (bank, bad, weight) in factors.items():
        if pairs.has_edge(a, b):
            raise ValueError("an edge must represent one occurrence of one selector")
        pairs.add_edge(a, b, selector=-selector, bank=bank, demanded=1 ^ bad, weight=weight)
    components = []
    clauses = Counter()
    for connected in nx.connected_components(pairs):
        if len(connected) > 3:
            raise ValueError("unsupported exterior component")
        edges = tuple(pairs.subgraph(connected).edges(data=True))
        if len(edges) == 3:
            if sum(data["demanded"] for _, _, data in edges) % 2 != 1:
                raise ValueError("balanced triangle")
            row = tuple(sorted(((-1 if data["bank"] else 1) * data["selector"]
                                for _, _, data in edges), key=abs))
            if len(set(map(abs, row))) != 3:
                raise ValueError("a clause needs three distinct selectors")
            clauses[row] += 1
        elif len(edges) != 1:
            raise ValueError("expected a triangle or an isolated padding edge")
        components.append((tuple(sorted(connected)), edges))
    if set().union(*(set(map(abs, row)) for row in clauses)) != {-p for p, _, _ in factors}:
        raise ValueError("every selector must occur in the recovered clauses")
    return clauses, components


def exterior_at_selectors(components, selectors):
    word = {}
    price = 0
    for names, edges in components:
        best_cost = None
        for bits in product((0, 1), repeat=len(names)):
            local = dict(zip(names, bits, strict=True))
            loss = sum(data["weight"] for a, b, data in edges
                       if selectors[data["selector"]] == data["bank"]
                       and (local[a] ^ local[b]) != data["demanded"])
            if best_cost is None or loss < best_cost:
                best_cost = loss
                chosen = local
        word.update(chosen)
        price += best_cost
    return word, price


@dataclass
class TriangleServicePair:
    length: int
    old_loss: int
    shared_cost: int
    costs: tuple
    words: tuple
    clauses: Counter


@dataclass
class TriangleServiceLayout:
    names: set
    coordinates: dict
    components: list
    clauses: Counter
    source: object

    def fit(self, choose, *, copy_counts=False):
        selectors = self.source.fit().word if choose is None else choose(
            self.clauses.copy() if copy_counts else self.clauses)
        exterior, price = exterior_at_selectors(self.components, selectors)
        restored = {v: exterior[self.coordinates[v][0]] ^ self.coordinates[v][1] for v in self.names}
        return self.source.cost(selectors), price, restored


def triangle_service_layouts(raw, stars, lengths, source_type):
    """Identify the measured old clauses before selecting an old word."""
    names = {abs(v) for _, a, b in raw.rows for v in (a, b)}
    if lengths is None:
        candidates = block_lengths(len(stars))
    else:
        candidates = lengths(raw) if callable(lengths) else lengths
    for length, quotient in full_block_quotients(raw, candidates):
        coords = quotient.coordinates
        try:
            factors = pool_stars(((star, 1) for star in stars.values()), coords)
            clauses, components = read_triangle_clauses(factors)
            source = source_type(clauses)
        except ValueError:
            continue
        del factors
        yield length, TriangleServiceLayout(names, coords, components, clauses, source)


def triangle_service_exteriors(raw, stars, choose, lengths, source_type):
    """Yield the two-orientation exterior data from each actually recognized signed quotient."""
    for length, layout in triangle_service_layouts(raw, stars, lengths, source_type):
        old_loss, price, restored = layout.fit(choose)
        yield length, old_loss, price, restored, layout.clauses


def numbered_triangle_services(printed, choose=None, *, lengths=None, source_type=BinaryLowSource):
    """Return a tested pair on a recognized quotient, without a block length or upstream names."""
    printed = tuple(tuple(row) for row in printed)
    raw, decorated = record_from_native(printed)
    stars = {s.pivot: raw.rows[30*i:30*(i+1)] for i, s in enumerate(raw.stars)}
    identity = {abs(v): abs(v) for row in printed for v in row}
    result = None
    for length, old_loss, price, restored, clauses in triangle_service_exteriors(
        raw, stars, choose, lengths, source_type
    ):
        words = []
        costs = []
        for flip in (0, 1):
            word, cost = complete_literal_word(printed, raw.rows, decorated, identity, stars,
                                               {v: b ^ flip for v, b in restored.items()})
            words.append(word)
            costs.append(cost)
        if sum(costs) > price:
            raise ArithmeticError("physical costs exceeded the fixed-selector charge")
        pair = TriangleServicePair(length, old_loss, price, tuple(costs),
                                   tuple(words), clauses)
        if result is None or (max(costs), sum(costs)) < (max(result.costs), sum(result.costs)):
            result = pair
        if max(costs) == 0:
            break
    return result
