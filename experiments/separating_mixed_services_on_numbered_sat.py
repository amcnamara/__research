"""Solve mixed signed service blocks by enumerating a minimum-cost vertex separator."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

import networkx as nx

from articulation_service_words_on_binary_low_sat import (
    binary_modes, block_service_word, matched_modes, service_slots,
)
from binary_low_services_on_numbered_sat import BinaryLowSource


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


def separator_or_matching_word(rows):
    """Retain the older matching candidate whenever the separator is unaffordable or infeasible."""
    rows = Counter(rows)
    try:
        word = separated_service_word(rows)
    except ValueError:
        word = None
    return BinaryLowSource(rows).fit().word if word is None else word
