"""Read a Boolean OR word from a supplied, possibly imperfect, signed color table."""

from collections import deque
from itertools import combinations

import networkx as nx


COLORS = frozenset(range(3))
CUTS = tuple(frozenset(s) for s in combinations(range(10), 5))


def greedy_root(graph, root, precolored=None):
    assigned = dict(precolored or {})
    queue = deque([root])
    seen = set(assigned) | {root}
    order = []
    while queue:
        site = queue.popleft()
        order.append(site)
        for other in graph[site]:
            if other not in seen:
                seen.add(other)
                queue.append(other)
    if len(seen) != len(graph):
        return None
    for site in reversed(order):
        used = {assigned[v] for v in graph[site] if v in assigned}
        assigned[site] = next(c for c in range(10) if c not in used)
    return assigned


def ten_colors(graph):
    assigned = {}
    for sites in nx.connected_components(graph):
        component = graph.subgraph(sites)
        root = next((v for v, d in component.degree() if d < 10), None)
        if root is not None:
            assigned.update(greedy_root(component, root))
            continue
        root = next(nx.articulation_points(component), None)
        if root is not None:
            for part in nx.connected_components(component.subgraph(sites - {root})):
                local = greedy_root(component.subgraph(part | {root}), root)
                # Normalize the articulation to palette color zero in every part.
                assigned.update({v: (c-local[root]) % 10 for v, c in local.items()})
            continue
        for root in component:
            coloring = None
            for a, b in combinations(component[root], 2):
                if component.has_edge(a, b):
                    continue
                coloring = greedy_root(component, root, {a: 0, b: 0})
                if coloring is not None:
                    break
            if coloring is not None:
                assigned.update(coloring)
                break
        else:
            raise ValueError("component has no ten-color Brooks ordering")
    return assigned


def palette(rows):
    graph = nx.Graph()
    occurrence = {}
    for row in rows:
        sites = tuple(map(abs, row))
        if len(sites) != 3 or len(set(sites)) != 3 or min(sites) < 1:
            raise ValueError("expected proper numbered triples")
        graph.add_edges_from(combinations(sites, 2))
        for v in sites:
            occurrence[v] = occurrence.get(v, 0) + 1
    if max(occurrence.values(), default=0) > 5:
        raise ValueError("the ten-color guarantee requires at most five occurrences")
    return ten_colors(graph)


def arc_bit(arc, winner, included):
    """Truth of the positive literal with ordered (displayed, opposite) colors."""
    a, b = arc
    if winner in arc:
        return int(a == winner)
    return int((a < b) == included)


def price(rows, word):
    return sum(not any(word[abs(v)] == (v > 0) for v in row) for row in rows)


def colored_word(clauses, arcs):
    rows = tuple(tuple(r) for r in clauses)
    aux = palette(rows)
    if set(aux) != set(arcs) or any(len(pair) != 2 or len(set(pair)) != 2
                                    or not set(pair) <= COLORS for pair in arcs.values()):
        raise ValueError("expected two distinct table colors for every named site")
    if not rows:
        return {}, 0
    best, best_price = None, len(rows) + 1
    for winner in sorted(COLORS):
        for cut in CUTS:
            word = {v: arc_bit(arcs[v], winner, aux[v] in cut) for v in aux}
            value = price(rows, word)
            if value < best_price:
                best, best_price = word, value
                if not best_price:
                    return best, best_price
    return best, best_price
