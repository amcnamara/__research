"""Discover separators of size at most two and charge their exact indexed CNF tables."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product

import networkx as nx

from maxsat_words_at_bounded_indexed_matching_deficiency import indexed_clauses, optimum_word, truth
from sat_words_by_maximum_matching_deficiency import matching_core


def shores(graph, separator):
    seen = set(separator)
    pieces = []
    for start in graph:
        if start in seen:
            continue
        seen.add(start)
        stack = [start]
        part = {start}
        while stack:
            for v in graph[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
                    part.add(v)
        pieces.append(part)
    if len(pieces) < 2:
        raise ArithmeticError("the proposed separator has only one shore")
    first, second = set(), set()
    for part in sorted(pieces, key=lambda p: (-len(p), min(p))):
        (first if len(first) <= len(second) else second).update(part)
    return first, second


def discover_cut(graph, bag_limit):
    if len(graph) <= bag_limit:
        return None
    # From a peripheral site, test central distance layers first to shorten a long chain.
    distances = nx.single_source_shortest_path_length(graph, min(graph))
    far = max(distances, key=distances.get)
    distances = nx.single_source_shortest_path_length(graph, far)
    diameter = max(distances.values())
    order = sorted(graph, key=lambda v: (abs(2*distances[v]-diameter), v))
    cuts = set(nx.articulation_points(graph))
    if cuts:
        sep = (next(v for v in order if v in cuts),)
        return sep, *shores(graph, sep)
    # On a biconnected graph a pair {v,w} separates exactly when w is an
    # articulation of G-v. Test every v until a usable split is found.
    for v in order:
        nodes = set(graph)-{v}
        cuts = list(nx.articulation_points(graph.subgraph(nodes)))
        if cuts:
            sep = tuple(sorted((v, min(cuts, key=lambda w: (abs(2*distances[w]-diameter), w)))))
            return sep, *shores(graph, sep)
    return None


def separator_bags(graph, bag_limit):
    """Each edge in the resulting bag forest carries its one- or two-variable intersection."""
    if type(bag_limit) is not int or bag_limit < 3:
        raise ValueError("the unsplit bag size must be an integer of at least three")
    tree = nx.Graph()
    bags = {}
    pending = []
    for i, region in enumerate(nx.connected_components(graph)):
        pending.append((i, graph.subgraph(region).copy()))
        tree.add_node(i)
    next_id = len(pending)
    while pending:
        i, current = pending.pop()
        result = discover_cut(current, bag_limit)
        if result is None:
            bags[i] = frozenset(current)
            continue
        sep, left, right = result
        # Keep the smallest named site on the old side when there is a choice.
        if min(right) < min(left):
            left, right = right, left
        left.update(sep)
        right.update(sep)
        j = next_id
        next_id += 1
        for other in tuple(tree[i]):
            previous = tree[i][other]["sites"]
            if not left.issuperset(previous):
                if not right.issuperset(previous):
                    raise ArithmeticError("a split separated an established interface clique")
                tree.remove_edge(i, other)
                tree.add_edge(j, other, sites=previous)
        tree.add_edge(i, j, sites=sep)
        for name, part in ((i, left), (j, right)):
            sub = current.subgraph(part).copy()
            if len(sep) == 2:
                sub.add_edge(*sep)
            pending.append((name, sub))
    return bags, tree


@dataclass(frozen=True)
class SeparatorPrice:
    bag: int
    sites: int
    boundary: tuple
    values: tuple
    deficits: tuple
    received_rows: int
    copies: int


def corner_rows(boundary, prices):
    """The clause for a corner is false exactly there. Preserve all its indexed copies."""
    floor = min(prices)
    rows = []
    for bits, price in zip(product((0, 1), repeat=len(boundary)), prices, strict=True):
        row = tuple(-v if bit else v for v, bit in zip(boundary, bits, strict=True))
        rows.extend([row]*(price-floor))
    return floor, rows


def two_separator_word(clauses, *, limit, bag_limit=32, prices=None):
    if type(limit) is not int or limit < 0:
        raise ValueError("the conditional deficiency limit must be a nonnegative integer")
    original = tuple(map(tuple, clauses))
    rows = indexed_clauses(original)
    graph = nx.Graph()
    graph.add_nodes_from(sorted({abs(lit) for row in original for lit in row}))
    for row in rows:
        graph.add_edges_from(combinations(map(abs, row), 2))
    bags, tree = separator_bags(graph, bag_limit)
    containing = defaultdict(set)
    for i, bag in bags.items():
        for v in bag:
            containing[v].add(i)
    owned = defaultdict(list)
    optimum = 0
    for row in rows:
        if not row:
            optimum += 1
            continue
        owners = set.intersection(*(containing[abs(lit)] for lit in row))
        if not owners:
            raise ArithmeticError("an original indexed row has no owning bag")
        owned[min(owners)].append(row)

    parent = {}
    order = []
    for root in sorted(tree):
        if root in parent:
            continue
        parent[root] = None
        order.append(root)
        for i, j in nx.dfs_edges(tree, root):
            parent[j] = i
            order.append(j)
    tables = {}
    choices = {}
    boundaries = {}
    for i in reversed(order):
        boundary = () if parent[i] is None else tree[i][parent[i]]["sites"]
        boundaries[i] = boundary
        local = owned[i].copy()
        floor = 0
        for child in tree[i]:
            if child == parent[i]:
                continue
            base, paid = corner_rows(boundaries[child], tables[child])
            floor += base
            local.extend(paid)
        values, deficits = [], []
        for bits in product((0, 1), repeat=len(boundary)):
            pin = dict(zip(boundary, bits))
            remaining = []
            forced = 0
            for row in local:
                if any(abs(lit) in pin and truth(lit, pin) for lit in row):
                    continue
                residual = tuple(lit for lit in row if abs(lit) not in pin)
                if residual:
                    remaining.append(residual)
                else:
                    forced += 1
            if prices is not None:
                deficits.append(matching_core(remaining)[0])
            word, loss = optimum_word(remaining, limit=limit)
            values.append(floor+forced+loss)
            choices[i, bits] = {v: pin[v] if v in pin else word.get(v, 0) for v in bags[i]}
        tables[i] = tuple(values)
        if prices is not None:
            prices.append(SeparatorPrice(i, len(bags[i]), boundary, tuple(values), tuple(deficits),
                                         len(local)-len(owned[i]), sum(v-min(values) for v in values)))
        if parent[i] is None:
            optimum += values[0]
    word = {}
    for i in order:
        bits = tuple(word[v] for v in boundaries[i])
        word.update(choices[i, bits])
    if sum(not any(truth(lit, word) for lit in row) for row in original) != optimum:
        raise ArithmeticError("the returned word disagrees with the indexed two-terminal prices")
    return word, optimum


def two_separator_old_word(counts, *, log_multiplier=1, prices=None):
    from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
    from positive_prices_at_six_use_sat_conflict_roots import price_chart, repair_old

    if type(log_multiplier) is not int or log_multiplier < 0:
        raise ValueError("expected a nonnegative integer logarithmic multiplier")
    source = ConflictTreeSource(counts)
    chart = price_chart(source)
    limit = log_multiplier*((len(chart.primary)+1).bit_length()-1)
    model, optimum = two_separator_word(chart.primary+chart.side, limit=limit, prices=prices)
    word, actual = repair_old(source, chart, model)
    if actual != optimum:
        raise ArithmeticError("physical completion disagrees with the indexed two-site optimum")
    return word


def two_separator_center(rows):
    from charged_quartet_cuts_on_expanding_sat_sources import majority_word
    from collections import Counter

    rows = tuple(map(tuple, rows))
    try:
        return two_separator_old_word(Counter(rows))
    except ValueError:
        return majority_word(rows)


def numbered_two_separator_word(printed, repetitions):
    from merging_differently_trimmed_queries_on_twin_sat_sites import twin_numbered_word

    return twin_numbered_word(printed, repetitions, two_separator_center)
