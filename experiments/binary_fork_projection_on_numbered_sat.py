"""Eliminate nonfork service choices and recover a word when the resulting clauses are binary."""

from collections import Counter, defaultdict
from dataclasses import dataclass

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource
from implication_pair_selection import solve_binary
from separating_mixed_services_on_numbered_sat import (
    numbered_service_pair, separated_numbered_pair, separator_or_matching_word,
)


@dataclass
class ForkFormula:
    variables: tuple
    clauses: tuple


def fork_formula(source, pins=None):
    """Project to unpinned forks. A pin fixes an entire allowed service mask at a named high."""
    pins = {} if pins is None else pins
    if any(h not in source.highs or mask not in source.highs[h].maximal for h, mask in pins.items()):
        raise ValueError("expected a named high and one of its maximal service masks")
    variables = tuple(h for h in source.forks if h not in pins)
    indices = {h: i for i, h in enumerate(variables, 1)}
    free, flexible, literals = set(), {}, {}
    graph = nx.MultiGraph()
    for high, table in source.highs.items():
        masks = (pins[high],) if high in pins else table.maximal
        for port in (1, 2, 4):
            endpoint = (high, port)
            if all(mask & port for mask in masks):
                free.add(endpoint)
            elif any(mask & port for mask in masks):
                if high in indices:
                    literals[endpoint] = indices[high] if masks[1] & port else -indices[high]
                else:
                    # The varying ports are either one parallel pair or a three-port group of rank two.
                    flexible[endpoint] = high
                    graph.add_node(high)

    direct, boundary = [], defaultdict(list)
    open_groups = set()
    for ends in source.ends.values():
        groups = [flexible[end] for end in ends if end in flexible]
        if len(groups) == 2:
            graph.add_edge(*groups)
            continue
        if any(end in free for end in ends):
            open_groups.update(groups)
            continue
        requests = [literals[end] for end in ends if end in literals]
        if groups:
            boundary[groups[0]].extend(requests)
        else:
            direct.append(requests)

    for component in nx.connected_components(graph):
        if open_groups.isdisjoint(component) and sum(graph.degree(v) for v in component) < 2*len(component):
            direct.append([lit for v in component for lit in boundary[v]])
    clauses = []
    for row in direct:
        signed = set(row)
        if all(-lit not in signed for lit in signed):
            clauses.append(tuple(sorted(signed)))
    return ForkFormula(variables, tuple(clauses))


def projected_service_word(rows, pins=None):
    """Decide binary projected formulas and lift a satisfying assignment to the old named sites."""
    source = BinaryLowSource(Counter(rows))
    formula = fork_formula(source, pins)
    if () in formula.clauses:
        return None
    if any(len(row) > 2 for row in formula.clauses):
        raise ValueError("the projected fork formula has a clause of length greater than two")
    solution = solve_binary(len(formula.variables), [(row[0], row[-1]) for row in formula.clauses])
    if solution is None:
        return None
    modes = dict(pins or {})
    for i, high in enumerate(formula.variables, 1):
        modes[high] = source.highs[high].maximal[int(i in solution)]
    word = source.match(modes)
    if source.cost(word):
        raise ArithmeticError("the projected solution did not extend to its signed clauses")
    return word


def projected_or_previous_word(rows):
    try:
        word = projected_service_word(rows)
    except ValueError:
        word = None
    return separator_or_matching_word(rows) if word is None else word


def projected_numbered_pair(printed, repetitions):
    """Keep the prior return and compare both complete physical words on the received clauses."""
    printed = tuple(tuple(row) for row in printed)
    projected = numbered_service_pair(printed, repetitions, projected_or_previous_word)
    if max(projected.costs) == 0:
        return projected
    prior = separated_numbered_pair(printed, repetitions)
    return min((prior, projected), key=lambda pair: (max(pair.costs), sum(pair.costs)))
