"""Choose the received pivot banks by the mean weight of their active signed cycle repairs."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import pooled_trials
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from completing_returned_sat_banks_on_weighted_pair_blocks import physical_bank_word
from gaussian_witnesses_on_signed_ordinary_triples import loss
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word, lift_literal_word


@dataclass
class CycleBlock:
    edges: tuple
    terms: tuple
    selectors: tuple
    simple_cycle: bool
    universal_word: dict | None
    event: tuple | None = None
    unit: int = 0
    table: dict | None = None

    def conditional(self, pins):
        if self.universal_word is not None:
            return Fraction(0)
        if self.event is not None:
            if any(p in pins and pins[p] != b for p, b in self.event):
                return Fraction(0)
            return Fraction(self.unit, 1 << sum(p not in pins for p, _ in self.event))
        total = sum(price for bits, price in self.table.items()
                    if all(p not in pins or pins[p] == bit for p, bit in zip(self.selectors, bits)))
        return Fraction(total, 1 << sum(p not in pins for p in self.selectors))

    def solve(self, orientation):
        if self.universal_word is not None:
            return 0, self.universal_word
        costs = {edge: [0, 0] for edge in self.edges}
        for p, bank, edge, forbidden, weight in self.terms:
            if orientation[p] == bank:
                costs[edge][forbidden] += weight
        if self.simple_cycle or len(self.edges) == 1:
            differences = {edge: int(c[1] < c[0]) for edge, c in costs.items()}
            if self.simple_cycle and sum(differences.values()) % 2:
                edge = min(self.edges, key=lambda e: (abs(costs[e][0]-costs[e][1]), e))
                differences[edge] ^= 1
            signed = [(u, v if differences[u,v] else -v) for u,v in self.edges]
            word = forest_word(signed)
            if parity_error(signed, word):
                raise ArithmeticError("the corrected cycle does not integrate")
            return sum(costs[edge][d] for edge, d in differences.items()), word

        sites = sorted({v for edge in self.edges for v in edge})
        best = None
        for bits in product((0, 1), repeat=len(sites)-1):
            word = dict(zip(sites, (0, *bits)))
            price = sum(c[word[a]^word[b]] for (a,b),c in costs.items())
            if best is None or price < best[0]:
                best = (price, word)
                if price == 0:
                    break
        return best


def charged_blocks(factors, cap):
    graph = nx.Graph()
    terms = defaultdict(list)
    for (neg, a, b), (bank, forbidden, weight) in factors.items():
        p = -neg
        if p <= 0 or not 0 < a < b or bank not in (0,1) or forbidden not in (0,1) or weight <= 0:
            raise ValueError("expected positive weighted factors on two distinct numbered sites")
        edge = (a,b)
        graph.add_edge(*edge)
        terms[edge].append((p,bank,edge,forbidden,weight))
    blocks = []
    for section in nx.biconnected_component_edges(graph):
        edges = tuple(sorted((min(u,v),max(u,v)) for u,v in section))
        rows = tuple(t for e in edges for t in terms[e])
        owners = tuple(sorted({t[0] for t in rows}))
        signed = [(a, -b if forbidden else b) for _, _, (a,b), forbidden, _ in rows]
        word = forest_word(signed)
        sites = {v for e in edges for v in e}
        # A simple biconnected graph with as many edges as vertices is a single cycle.
        block = CycleBlock(edges, rows, owners, len(edges) == len(sites),
                           word if parity_error(signed,word) == 0 else None)
        blocks.append(block)
        if block.universal_word is not None:
            continue
        single_cycle = (block.simple_cycle and all(len(terms[e]) == 1 for e in edges)
                        or len(edges) == 1 and len(rows) == 2)
        if single_cycle:
            demands = {(p,bank) for p,bank,_,_,_ in rows}
            if len(demands) == len(owners):
                block.event = tuple(sorted(demands))
                block.unit = min(t[4] for t in rows)
            else:
                block.event = ()
            continue
        if len(owners) > cap or (len(sites) > cap and not block.simple_cycle and len(edges) > 1):
            return None
        block.table = {bits: block.solve(dict(zip(owners,bits)))[0]
                       for bits in product((0,1),repeat=len(owners))}
    return blocks


@dataclass
class CycleFit:
    word: dict
    orientation: dict
    errors: int
    expected: Fraction
    block_counts: tuple


def fit_cycle_charges(factors, cap):
    blocks = charged_blocks(factors,cap)
    if blocks is None:
        return None
    expected = sum((block.conditional({}) for block in blocks), Fraction(0))
    incident = defaultdict(list)
    for block in blocks:
        for p in block.selectors:
            incident[p].append(block)
    pins = {}
    for p, touched in sorted(incident.items()):
        def price(bit):
            pins[p] = bit
            return sum(block.conditional(pins) for block in touched)
        zero, one = price(0), price(1)
        pins[p] = int(one < zero)

    signed = []
    total = 0
    for block in blocks:
        price, local = block.solve(pins)
        if price != block.conditional(pins):
            raise ArithmeticError("an active block did not attain its measured charge")
        total += price
        signed.extend((u, v if local[u] ^ local[v] else -v) for u,v in block.edges)
    word = forest_word(signed)
    attained = sum(w for (neg,a,b),(bank,bad,w) in factors.items()
                   if pins[-neg] == bank and word[a] ^ word[b] == bad)
    if parity_error(signed,word) or attained != total or total > expected:
        raise ArithmeticError("the block choices do not realize the charged bank cost")
    counts = (sum(b.universal_word is not None for b in blocks),
              sum(b.event is not None for b in blocks), sum(b.table is not None for b in blocks))
    return CycleFit(word,pins,total,expected,counts)


@dataclass
class NumberedCyclePair:
    length: int | None
    fit: CycleFit | None
    costs: tuple
    words: tuple


def conditional_numbered_pair(printed, *, keep_banks=False):
    """Decode every certified divisor and select by the larger of the two native losses."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    stars = {s.pivot: source.rows[30*j:30*j+30] for j,s in enumerate(source.stars)}
    sites = {abs(v) for row in source.rows for v in row[1:]}
    physical = {abs(v): abs(v) for row in printed for v in row}
    cap = max(2, len(stars).bit_length()-1)

    def complete(bits, length, fit, coordinates=None):
        pivots = physical_bank_word(stars,coordinates,fit.orientation) if keep_banks and fit else None
        results = []
        for flip in (0,1):
            raw = {v: b ^ flip for v,b in bits.items()}
            if pivots is None:
                output = complete_literal_word(printed,source.rows,decorated,physical,stars,raw)
            else:
                raw.update(pivots)
                output = lift_literal_word(printed,source.rows,decorated,physical,raw,loss(source.rows,raw))
            results.append(output)
        costs = tuple(c for _, c in results)
        if fit is not None and (sum(costs) > fit.errors or keep_banks and sum(costs) != fit.errors):
            raise ArithmeticError("the two physical returns disagree with the common-bank price")
        return NumberedCyclePair(length,fit,costs,tuple(w for w,_ in results))

    best = None
    for length, coordinates, factors in pooled_trials(source,stars):
        fit = fit_cycle_charges(factors,cap)
        if fit is None:
            continue
        bits = {v: fit.word[coordinates[v][0]] ^ coordinates[v][1] for v in sites}
        pair = complete(bits,length,fit,coordinates)
        if best is None or (max(pair.costs),sum(pair.costs)) < (max(best.costs),sum(best.costs)):
            best = pair
        if max(best.costs) == 0:
            return best
    fallback = complete(dict.fromkeys(sites,0),None,None)
    return min((best,fallback),key=lambda r:(max(r.costs),sum(r.costs))) if best is not None else fallback
