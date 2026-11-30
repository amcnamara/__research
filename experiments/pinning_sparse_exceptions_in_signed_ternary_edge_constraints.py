"""Choose variable pins of maximum covered weight before relaxing exceptional ternary tables."""

from collections import Counter, defaultdict
from itertools import product

import networkx as nx

from ternary_edge_factors_from_signed_sat_clauses import SPECIAL_SHIFTS, matching_tables, table_word


def is_exchange(mask):
    return mask in matching_tables() or mask in SPECIAL_SHIFTS


def cover_pins(weights, budget):
    """Maximize the total weight of scopes hit by at most budget variables of degree at most two."""
    if budget < 0 or any(w <= 0 for w in weights.values()):
        raise ValueError("expected a nonnegative budget and positive scope weights")
    ordered = sorted(weights)
    ends = defaultdict(list)
    for i, scope in enumerate(ordered):
        for v in scope:
            ends[v].append(i)
    if any(len(near) > 2 for near in ends.values()):
        raise ValueError("a pin meets more than two candidate scopes")
    if not ordered or not budget:
        return set()
    n = len(ordered)
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    for v, near in sorted(ends.items()):
        if len(near) == 2:
            a, b = near
            graph.add_edge(a, b, pin=v, weight=weights[ordered[a]]+weights[ordered[b]])
    budget = min(budget, n)
    if len(set(weights.values())) == 1:
        pairs = sorted(tuple(sorted(edge)) for edge in nx.max_weight_matching(graph, maxcardinality=True))
        chosen = {graph[a][b]["pin"] for a, b in pairs[:budget]}
        for scope in ordered:
            if len(chosen) == budget:
                break
            if chosen.isdisjoint(scope):
                chosen.add(scope[0])
        return chosen

    # An original edge represents a pair and its private leaf represents a singleton.
    for i, scope in enumerate(ordered):
        graph.add_edge(i, n+i, pin=scope[0], weight=weights[scope])
    # A perfect matching leaves exactly budget edges between the first 2n vertices.
    for filler in range(2*n, 4*n-2*budget):
        graph.add_edges_from((filler, v, {"weight": 0}) for v in range(2*n))
    matching = nx.max_weight_matching(graph, maxcardinality=True)
    if 2*len(matching) != len(graph):
        raise ArithmeticError("the prescribed-size coverage matching was infeasible")
    return {graph[a][b]["pin"] for a, b in matching if max(a, b) < 2*n}


def pin_mask(scope, pins):
    fixed = sum(1 << i for i, v in enumerate(scope) if v in pins)
    value = sum(pins.get(v, 0) << i for i, v in enumerate(scope))
    return sum(1 << x for x in range(8) if x & fixed == value)


def sparse_edge_word(rows, tables, forced=(), budget=None):
    """Bounded enumeration on received signs, with exact literal loss for every returned word."""
    variables = {v for scope in tables for v in scope}
    if any(n > 2 for n in Counter(v for s in tables for v in s).values()):
        raise ValueError("the work input has a site in more than two scopes")
    if not set(forced) <= variables:
        raise ValueError("a forced truth bit is missing from the work input")
    if 0 in tables.values():
        return None, None
    forced = dict.fromkeys(forced, 1)
    weights = {}
    for row, count in Counter(tuple(sorted(row, key=abs)) for row in rows).items():
        scope = tuple(map(abs, row))
        if not is_exchange(tables[scope]) and forced.keys().isdisjoint(scope):
            weights[scope] = max(count, weights.get(scope, 0))
    if budget is None:
        budget = (len(tables).bit_length()-1)//2
    selected = sorted(cover_pins(weights, budget))
    fixed = set(selected) | forced.keys()
    dropped = {s for s in weights if fixed.isdisjoint(s)}
    allowance = sum(weights[s] for s in dropped)
    retained = [(s, mask) for s, mask in tables.items() if s not in dropped]
    best = None
    best_loss = None
    for bits in product((0, 1), repeat=len(selected)):
        pins = forced | dict(zip(selected, bits))
        constrained = {s: mask & pin_mask(s, pins) if not fixed.isdisjoint(s) else mask
                       for s, mask in retained}
        partial = table_word(constrained)
        if partial is None:
            continue
        word = dict.fromkeys(variables, 0) | partial
        cost = sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in rows)
        if cost > allowance:
            raise ArithmeticError("a feasible pin branch exceeded the discarded scope weight")
        if best is None or cost < best_loss:
            best, best_loss = word, cost
        if not cost:
            break
    return best, allowance
