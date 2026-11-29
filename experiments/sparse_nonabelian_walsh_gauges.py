"""Fit finite-group edge gauges and sample sparse Walsh transports on the registered base."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product

import networkx as nx

from sampling_sparse_klein_walsh_returns import SparseKleinWalshLaw, compose_projectively
from sampling_walsh_sources_with_two_sheet_twists import dual_return
from walsh_transport_on_four_sheet_expanders import inverse_action


def canonical(action):
    return tuple(action) if action[0] > 0 else tuple(-v for v in action)


@dataclass
class GroupTables:
    elements: tuple
    index: dict
    multiply: tuple
    inverse: tuple


def finite_group_tables(actions):
    """Close the received signed permutations modulo simultaneous negation."""
    actions = tuple(tuple(a) for a in actions)
    width = len(actions[0]) if actions else 16
    identity = tuple(range(1, width+1))
    if not width or any(sorted(map(abs, a)) != list(identity) for a in actions):
        raise ValueError("the actions must be signed permutations of the same coordinates")
    generators = tuple(sorted({canonical(a) for a in actions}))
    elements = [identity]
    index = {identity: 0}
    for g in elements:
        for p in generators:
            h = compose_projectively(g, p)
            if h not in index:
                index[h] = len(elements)
                elements.append(h)
    multiply = tuple(tuple(index[compose_projectively(g, h)] for h in elements) for g in elements)
    inverse = tuple(index[canonical(inverse_action(g))] for g in elements)
    return GroupTables(tuple(elements), index, multiply, inverse)


def directed_neighbors(n, edges, tables):
    neighbors = [[] for _ in range(n)]
    for u, v, p in edges:
        neighbors[u].append((v, p))
        neighbors[v].append((u, tables.inverse[p]))
    return neighbors


def forest_gauge(n, edges, tables):
    """Propagate along a spanning forest, inverting labels on reverse traversals."""
    neighbors = directed_neighbors(n, edges, tables)
    gauge = [None]*n
    for root in range(n):
        if gauge[root] is not None:
            continue
        gauge[root] = 0
        queue = [root]
        for u in queue:
            for v, p in neighbors[u]:
                if gauge[v] is None:
                    gauge[v] = tables.multiply[gauge[u]][p]
                    queue.append(v)
    return tuple(gauge)


def residual_edges(edges, gauge, tables):
    """The difference colors satisfy c_u r_uv = c_v on each agreeing edge."""
    mul, inv = tables.multiply, tables.inverse
    return [(u, v, mul[mul[gauge[u]][p]][inv[gauge[v]]]) for u, v, p in edges]


def compress(n, edges, gauge, tables, budget):
    residual = residual_edges(edges, gauge, tables)
    bad = [(u, v, p) for u, v, p in residual if p]
    terminals = sorted({w for u, v, _ in bad for w in (u, v)})
    if not terminals:
        return gauge
    ordinary = nx.DiGraph()
    ordinary.add_nodes_from(range(n))
    for u, v, p in residual:
        if not p:
            ordinary.add_edge(u, v, capacity=1)
            ordinary.add_edge(v, u, capacity=1)
    limit = 2*budget
    mul = tables.multiply

    @cache
    def isolated(group):
        # A legal separating cut has cost at most the number of ordinary edges.
        network = ordinary.copy()
        for v in terminals:
            edge = (n, v) if v in group else (v, n+1)
            network.add_edge(*edge, capacity=len(edges)+1)
        value, (source_side, _) = nx.minimum_cut(network, n, n+1)
        return value, source_side-{n}

    for suffix in product(range(len(tables.elements)), repeat=len(terminals)-1):
        pins = dict(zip(terminals, (0, *suffix)))
        missed = sum(mul[pins[u]][p] != pins[v] for u, v, p in bad)
        if missed > limit:
            continue
        classes = {}
        for v, color in pins.items():
            classes.setdefault(color, set()).add(v)
        differences = [0]*n
        for color, sites in classes.items():
            if color:
                capacity, side = isolated(frozenset(sites))
                if capacity > limit-missed:
                    break
                for v in side:
                    # Pins of other colors stay outside. Any final disagreement
                    # crosses the boundary of at least one chosen side.
                    differences[v] = color
        else:
            score = missed + sum(differences[u] != differences[v] for u, v in ordinary.edges if u < v)
            if score <= limit:
                return tuple(mul[c][g] for c, g in zip(differences, gauge))
    return None


def fit_with_budget(n, coded_edges, tables, budget):
    """Failure certifies OPT > budget. Every returned fit has at most twice the budget."""
    if budget < 0:
        raise ValueError("use a nonnegative disagreement budget")
    edges = list(coded_edges)
    gauge = forest_gauge(n, edges, tables)
    if sum(bool(p) for _, _, p in residual_edges(edges, gauge, tables)) <= 2*budget:
        return gauge
    if budget == 0:
        return None
    prefix = []
    misses = 0
    for u, v, p in edges:
        prefix.append((u, v, p))
        misses += tables.multiply[gauge[u]][p] != gauge[v]
        if misses > 2*budget:
            gauge = compress(n, prefix, gauge, tables, budget)
            if gauge is None:
                return None
            misses = sum(tables.multiply[gauge[a]][r] != gauge[b] for a, b, r in prefix)
    return gauge


def refine(n, edges, gauge, tables, gap, lower):
    if gap <= 0:
        raise ValueError("the exact refinement needs a positive certified graph gap")
    residual = residual_edges(edges, gauge, tables)
    bad = [(u, v) for u, v, p in residual if p]
    best = len(bad)
    if best == lower:
        return gauge
    neighbors = directed_neighbors(n, residual, tables)
    # The sum of the color-class boundaries is at most twice the two fit costs.
    bound = min(n, int(4*best/Fraction(gap)))
    mul = tables.multiply
    zeros = (0,)*n
    best_word = zeros
    seeds = frozenset(v for pair in bad for v in pair)
    stack = [(zeros, frozenset(), seeds, 0, best)]
    while stack:
        word, seen, pending, used, score = stack.pop()
        if score < best:
            best, best_word = score, word
            if best == lower:
                break
        if not pending or used == bound:
            continue
        u = min(pending)
        rest, decided = pending-{u}, seen|{u}
        stack.append((word, decided, rest, used, score))
        row = neighbors[u]
        frontier = rest.union(v for v, _ in row)-decided
        before = sum(p != word[v] for v, p in row)  # word[u] is still the identity.
        for c in range(1, len(tables.elements)):
            after = sum(mul[c][p] != word[v] for v, p in row)
            stack.append((word[:u]+(c,)+word[u+1:], decided, frontier, used+1, score+after-before))
    return tuple(mul[c][g] for c, g in zip(best_word, gauge))


def fit_group_gauge(neighbors, edges, *, gap=None):
    """Fit directed labels with g_u P_uv = g_v; a supplied certified gap enables exact refinement."""
    edges = tuple(edges)
    graph_edges = {tuple(sorted((u, v))) for u, row in enumerate(neighbors) for v in row}
    labels = {tuple(sorted((u, v))) for u, v, *_ in edges}
    if len(graph_edges) != len(edges) or graph_edges != labels or any(u == v for u,v in labels):
        raise ValueError("expected one directed label per simple graph edge")
    tables = finite_group_tables(p for *_, p in edges)
    coded = [(u, v, tables.index[canonical(p)]) for u, v, _, _, p in edges]
    n = len(neighbors)
    for budget in range(len(edges)+1):
        gauge = fit_with_budget(n, coded, tables, budget)
        if gauge is not None:
            break
    if gap is not None:
        gauge = refine(n, coded, gauge, tables, gap, budget)
    missed = tuple((u, v) for u, v, p in coded if tables.multiply[gauge[u]][p] != gauge[v])
    return tuple(tables.elements[g] for g in gauge), missed


class SparseGroupWalshLaw(SparseKleinWalshLaw):
    """Exact raw rejection and full microscopic completion for any registered finite return group."""

    def fit_gauge(self, recovered):
        for p in {action for *_, action in recovered}:
            dual_return(p)
        return fit_group_gauge(self.neighbors, recovered, gap=Fraction(3, 2))
