"""Solve mixed signed service blocks by enumerating a minimum-cost vertex separator."""

from collections import Counter
from fractions import Fraction
from functools import partial
from itertools import product
from math import prod

import networkx as nx

from articulation_service_words_on_binary_low_sat import (
    binary_modes, block_service_word, matched_modes, service_slots,
)
from binary_low_services_on_numbered_sat import BinaryLowSource
from charged_quartet_cuts_on_expanding_sat_sources import numbered_primary_exteriors
from css_regular_recognition import linear_solve
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from ordered_connected_words_from_weighted_signed_cuts import VerifiedPair
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
from reading_union_labels_on_punctured_folded_sat_scopes import punctured_domain_relations
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def mask_capacities(size):
    """Integer prices preserving the order of every product of at most size twos and threes."""
    lower, upper = Fraction(1), Fraction(2)
    power = 1
    for b in range(1, size + 1):
        power *= 3
        a = power.bit_length() - 1
        lower = max(lower, Fraction(a, b))
        upper = min(upper, Fraction(a + 1, b))
    return {1: 0, 2: lower.denominator + upper.denominator,
            3: lower.numerator + upper.numerator}


def minimum_service_separator(ends, options, *, unit=False):
    """Cut all fork-to-three-choice paths. Either endpoint of a path may be cut."""
    forks = [h for h, masks in options.items() if service_slots(masks) is None]
    triples = [h for h, masks in options.items() if len(masks) == 3]
    if not forks or not triples:
        return ()
    prices = dict.fromkeys((1, 2, 3), 1) if unit else mask_capacities(len(options))
    hard = 1 + sum(prices[len(masks)] for masks in options.values())
    graph = nx.DiGraph()
    start, finish = object(), object()
    for h, masks in options.items():
        graph.add_edge((h, 0), (h, 1), capacity=prices[len(masks)])
    for h in forks:
        graph.add_edge(start, (h, 0), capacity=hard)
    for h in triples:
        graph.add_edge((h, 1), finish, capacity=hard)
    for (a, _), (b, _) in ends.values():
        graph.add_edge((a, 1), (b, 0), capacity=hard)
        graph.add_edge((b, 1), (a, 0), capacity=hard)
    _, (left, right) = nx.minimum_cut(graph, start, finish)
    return tuple(h for h in options if (h, 0) in left and (h, 1) in right)


def solve_with_pins(ends, options, pins):
    """Check every low after fixing the entire service mask at each pinned high."""
    if any(mask not in options[h] for h, mask in pins.items()):
        raise ValueError("a pinned mask must be among the high's allowed choices")
    graph = nx.Graph()
    graph.add_nodes_from(h for h in options if h not in pins)
    remaining = {}
    for low, endpoints in ends.items():
        if any(pins.get(h, 0) & port for h, port in endpoints):
            continue
        free = tuple((h, port) for h, port in endpoints if h not in pins)
        if not free:
            return None
        remaining[low] = free
        if len(free) == 2:
            graph.add_edge(free[0][0], free[1][0])

    pieces = list(nx.connected_components(graph))
    owner = {h: i for i, piece in enumerate(pieces) for h in piece}
    local_edges = [{} for _ in pieces]
    for low, endpoints in remaining.items():
        local_edges[owner[endpoints[0][0]]][low] = endpoints
    result = dict(pins)
    for piece, edges in zip(pieces, local_edges, strict=True):
        local = {h: options[h] for h in piece}
        if all(service_slots(masks) is not None for masks in local.values()):
            modes = matched_modes(edges, local)
        elif all(len(masks) <= 2 for masks in local.values()):
            modes = binary_modes(edges, local)
        else:
            raise ValueError("uncut component contains both a fork and a three-choice high")
        if modes is None:
            return None
        result.update(modes)
    return result


def separated_modes(ends, options, budget):
    separator = minimum_service_separator(ends, options)
    if prod(len(options[h]) for h in separator) > budget:
        raise ValueError("minimum separator enumeration exceeds the service trial budget")
    for masks in product(*(options[h] for h in separator)):
        result = solve_with_pins(ends, options, dict(zip(separator, masks, strict=True)))
        if result is not None:
            return result
    return None


def separated_service_word(rows, trial_budget=None):
    """Return a perfect old word, or None if the completed search proves infeasibility."""
    return block_service_word(Counter(rows), trial_budget, solve_block=separated_modes)


def separator_or_matching_word(rows, *, trial_budget=None):
    """Retain the older matching candidate whenever the separator is unaffordable or infeasible."""
    rows = Counter(rows)
    try:
        word = separated_service_word(rows, trial_budget)
    except ValueError:
        word = None
    return BinaryLowSource(rows).fit().word if word is None else word


def separated_numbered_pair(printed, repetitions, *, trial_budget=None):
    """Return two scored native words with complementary exterior bits, given only numbered clauses."""
    if trial_budget is not None and (type(trial_budget) is not int or trial_budget < 1):
        raise ValueError("expected a positive service enumeration budget")
    choose = partial(separator_or_matching_word, trial_budget=trial_budget)
    return numbered_service_pair(printed, repetitions, choose)


def numbered_service_pair(printed, repetitions, choose):
    """Apply an old-clause reader on every recognized triangle or complete signed-domain hypothesis."""
    printed = tuple(tuple(row) for row in printed)
    triangle = numbered_triangle_services(printed, choose)
    best = None
    if triangle is not None:
        best = VerifiedPair("signed triangles", triangle.length, None, None, triangle.costs, triangle.words)
        if max(best.costs) == 0:
            return best

    source, decorated = record_from_native(printed)
    stars = {s.pivot: source.rows[30*i:30*(i+1)] for i, s in enumerate(source.stars)}
    names = {abs(v) for _, a, b in source.rows for v in (a, b)}
    identity = {abs(v): abs(v) for row in printed for v in row}

    def complete(exterior, method, length=None):
        results = [complete_literal_word(printed, source.rows, decorated, identity, stars,
                                         {v: bit ^ flip for v, bit in exterior.items()})
                   for flip in (0, 1)]
        return VerifiedPair(method, length, None, None, tuple(cost for _, cost in results),
                            tuple(word for word, _ in results))

    def price(pair):
        return max(pair.costs), sum(pair.costs)

    constant = complete(dict.fromkeys(names, 0), "constant exterior")
    if best is None or price(constant) < price(best):
        best = constant
    if max(best.costs) == 0:
        return best

    # An odd literal triple passes after flipping both exteriors with its pivot held fixed.
    position = {v: i for i, v in enumerate(sorted(names | stars.keys()))}
    odd = linear_solve((sum(1 << position[abs(v)] for v in row), 1 ^ (sum(v < 0 for v in row) % 2))
                       for row in source.rows)
    if odd is not None:
        return complete({v: (odd >> position[v]) & 1 for v in names}, "odd literal triples")

    read_relations = partial(punctured_domain_relations, repetitions=repetitions)
    read_primary = partial(retained_primary_word, read_relations=read_relations, anchor_size=5)
    for length, exterior in numbered_primary_exteriors(source, names, choose, read_primary):
        candidate = complete(exterior, "punctured signed banks", length)
        if price(candidate) < price(best):
            best = candidate
            if max(best.costs) == 0:
                break
    return best
