"""Test pairwise pivot-bank conflicts on signed types recovered from one numbered SAT print."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product

import networkx as nx

from choosing_pivot_polarities_before_exterior_pairs import (
    forest_word, named_two_sat, pair_clauses, parity_error,
)
from direct_native_costs_on_pooled_numbered_sat_stars import pool_stars
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def signed_banks(factors):
    sides = defaultdict(list)
    for (selector, a, b), (bank, forbidden, _) in sorted(factors.items()):
        sides[-selector, bank].append((a, -b if forbidden else b))
    return {key: tuple(edges) for key, edges in sides.items()}


def first_orientation(selectors, clauses):
    """Lexicographically least globally feasible bank word in received signature order."""
    ordered = sorted(selectors)
    if all(any(lit < 0 for lit in clause) for clause in clauses):
        return dict.fromkeys(ordered, 0)
    word = named_two_sat(ordered, clauses)
    if word is None:
        return None
    pins = []
    for p in ordered:
        if word[p]:
            zero = named_two_sat(ordered, (*clauses, *pins, (-p, -p)))
            if zero is not None:
                word = zero
        lit = p if word[p] else -p
        pins.append((lit, lit))
    return word


@dataclass
class BankFit:
    word: dict
    orientation: dict
    clauses: tuple
    errors: int
    active_weight: int


def fit_bank_conflicts(factors):
    sides = signed_banks(factors)
    selectors = {p for p, _ in sides}
    clauses = pair_clauses(sides)
    orientation = first_orientation(selectors, clauses)
    if orientation is None:
        return None
    active = sorted((edge for p in selectors for edge in sides[p, orientation[p]]),
                    key=lambda pair: (abs(pair[0]), abs(pair[1]), pair[1] < 0))
    word = dict.fromkeys((abs(v) for bank in sides.values() for pair in bank for v in pair), 0)
    word.update(forest_word(active))
    errors = active_weight = 0
    for (p, a, b), (bank, forbidden, weight) in factors.items():
        if orientation[-p] == bank:
            active_weight += weight
            errors += weight * ((word[a] ^ word[b]) == forbidden)
    return BankFit(word, orientation, clauses, errors, active_weight)


@dataclass
class ProjectionAudit:
    complete: bool | None
    checked: int
    largest: int
    incompatible_word: dict | None
    block: tuple


def audit_projection(factors, clauses, selector_limit):
    """Decide universal extendibility of the pair projection on affordable signed blocks.

    A returned incompatible orientation satisfies all the initial binary clauses. None
    as the completeness verdict means that at least one block exceeded the explicit cap.
    """
    sides = signed_banks(factors)
    selectors = sorted({p for p, _ in sides})
    graph = nx.Graph()
    incident = defaultdict(list)
    for (p, bank), edges in sides.items():
        for a, b in edges:
            edge = (abs(a), abs(b))
            graph.add_edge(*edge)
            incident[edge].append((p, bank, (a, b)))
    checked = largest = 0
    skipped = False
    for block in nx.biconnected_component_edges(graph):
        terms = [t for a,b in block for t in incident[min(a,b),max(a,b)]]
        touched = sorted({p for p, _, _ in terms})
        largest = max(largest, len(touched))
        if len(terms) == 1:
            continue
        if len(touched) > selector_limit:
            skipped = True
            continue
        for bits in product((0,1), repeat=len(touched)):
            settings = dict(zip(touched, bits))
            active = [edge for p, bank, edge in terms if settings[p] == bank]
            checked += 1
            if not parity_error(active, forest_word(active)):
                continue
            pins = [((p if bit else -p),)*2 for p, bit in settings.items()]
            extension = named_two_sat(selectors, (*clauses, *pins))
            if extension is not None:
                return ProjectionAudit(False, checked, largest, extension,
                                       tuple(sorted({v for e in block for v in e})))
    return ProjectionAudit(None if skipped else True, checked, largest, None, ())


@dataclass
class NumberedBankPair:
    length: int | None
    fit: BankFit | None
    costs: tuple
    words: tuple


def pooled_trials(source, stars):
    for length, quotient in full_block_quotients(source, block_lengths(len(stars))):
        coords = quotient.coordinates
        factors = pool_stars(((star,1) for star in stars.values()), coords, keep_bank_order=True)
        yield length, coords, factors


def audit_numbered_bank_choices(printed):
    """List exact or capped projection certificates from the numbered clauses alone."""
    source, _ = record_from_native(tuple(printed))
    stars = {s.pivot: source.rows[30*i:30*i+30] for i,s in enumerate(source.stars)}
    limit = max(2, len(stars).bit_length()-1)
    for length, _, factors in pooled_trials(source, stars):
        clauses = pair_clauses(signed_banks(factors))
        yield length, audit_projection(factors, clauses, limit)


def numbered_bank_pair(printed):
    """Score complete private words for each certified numbering and return the lowest maximum."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    stars = {s.pivot: source.rows[30*i:30*i+30] for i,s in enumerate(source.stars)}
    exterior = {abs(v) for row in source.rows for v in row[1:]}
    physical = {abs(v): abs(v) for row in printed for v in row}

    def complete(bits, length, fit):
        outputs = [complete_literal_word(printed, source.rows, decorated, physical, stars,
                                         {v: value ^ bit for v,value in bits.items()})
                   for bit in (0,1)]
        costs = tuple(c for _, c in outputs)
        if fit is not None and sum(costs) > fit.errors:
            raise ArithmeticError("separate physical completion exceeded active signed conflicts")
        return NumberedBankPair(length, fit, costs, tuple(w for w, _ in outputs))

    best = None
    for length, coords, factors in pooled_trials(source, stars):
        fit = fit_bank_conflicts(factors)
        if fit is None:
            continue
        bits = {v: fit.word[coords[v][0]] ^ coords[v][1] for v in exterior}
        item = complete(bits, length, fit)
        if best is None or (max(item.costs),sum(item.costs)) < (max(best.costs),sum(best.costs)):
            best = item
        if max(best.costs) == 0:
            return best
    fallback = complete(dict.fromkeys(exterior,0), None, None)
    if best is None or (max(fallback.costs),sum(fallback.costs)) < (max(best.costs),sum(best.costs)):
        return fallback
    return best
