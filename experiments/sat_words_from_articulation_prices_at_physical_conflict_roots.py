"""Backtrace a minimum-loss word from indexed CNF prices at separating variables."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations

import networkx as nx

from maxsat_words_at_bounded_indexed_matching_deficiency import indexed_clauses, optimum_word, truth
from sat_words_by_maximum_matching_deficiency import matching_core, residual


@dataclass(frozen=True)
class BlockPrice:
    block: int
    boundary: int
    bit: int
    sites: int
    unary_copies: int
    indexed_rows: int
    deficit: int
    local_loss: int


def articulation_word(clauses, *, limit, prices=None, root=None):
    """Charge actual unary copies after subtraction. A block over budget raises before search."""
    if type(limit) is not int or limit < 0:
        raise ValueError("the local matching budget must be a nonnegative integer")
    original = tuple(map(tuple, clauses))
    sites = {abs(lit) for row in original for lit in row}
    rows = indexed_clauses(original)
    graph = nx.Graph()
    graph.add_nodes_from(sites)
    units = Counter()
    constant = 0
    for row in rows:
        if not row:
            constant += 1
        elif len(row) == 1:
            units[row[0]] += 1
        else:
            graph.add_edges_from(combinations(map(abs, row), 2))

    # Original names are positive. Negative names index the maximal edge blocks.
    tree = nx.Graph()
    tree.add_nodes_from(sorted(sites))
    edge_block = {}
    for j, edges in enumerate(nx.biconnected_component_edges(graph), 1):
        for v, w in edges:
            edge_block[min(v, w), max(v, w)] = -j
            tree.add_edge(-j, v)
            tree.add_edge(-j, w)
    owned = defaultdict(list)
    for row in rows:
        if len(row) > 1:
            v, w = sorted(map(abs, row[:2]))
            owned[edge_block[v, w]].append(row)

    # In each tree root at a variable. Each block receives just one boundary bit.
    if root is not None and root not in sites:
        raise ValueError("the proposed root variable is absent")
    starts = sorted(sites) if root is None else [root, *sorted(sites-{root})]
    parent = {}
    order = []
    for v in starts:
        if v in parent:
            continue
        parent[v] = None
        order.append(v)
        for u, child in nx.dfs_edges(tree, v):
            parent[child] = u
            order.append(child)

    values = {}
    choices = {}
    for v in reversed(order):
        children = [w for w in tree[v] if w != parent[v]]
        if v > 0:
            values[v] = tuple(units[v if bit == 0 else -v] +
                              sum(values[w][bit] for w in children) for bit in (0, 1))
            continue
        boundary = parent[v]
        floors = sum(min(values[w]) for w in children)
        requested = []
        for w in children:
            zero, one = values[w]
            if zero != one:
                requested.extend([(w if one < zero else -w,)] * abs(one-zero))
        costs = []
        for bit in (0, 1):
            pin = boundary if bit else -boundary
            local = [row for _, row in residual(owned[v], pin)] + requested
            if prices is not None:
                deficiency = matching_core(local)[0]
            word, loss = optimum_word(local, limit=limit)
            choices[v, bit] = {w: word.get(w, 0) for w in children}
            costs.append(floors+loss)
            if prices is not None:
                prices.append(BlockPrice(v, boundary, bit, len(children)+1,
                                         len(requested), len(local), deficiency, loss))
        values[v] = tuple(costs)

    model = {}
    optimum = constant
    for v in order:
        if parent[v] is None:
            zero, one = values[v]
            model[v] = int(one < zero)
            optimum += min(zero, one)
        elif v < 0:
            model.update(choices[v, model[parent[v]]])
    if sum(not any(truth(lit, model) for lit in row) for row in original) != optimum:
        raise ArithmeticError("the backtrace disagrees with the original indexed loss")
    return model, optimum


def articulation_old_word(counts, *, log_multiplier=1, prices=None):
    from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
    from positive_prices_at_six_use_sat_conflict_roots import price_chart, repair_old

    if type(log_multiplier) is not int or log_multiplier < 0:
        raise ValueError("expected a nonnegative integer logarithmic multiplier")
    source = ConflictTreeSource(counts)
    chart = price_chart(source)
    budget = log_multiplier*((len(chart.primary)+1).bit_length()-1)
    model, minimum = articulation_word(chart.primary+chart.side, limit=budget, prices=prices)
    word, loss = repair_old(source, chart, model)
    if loss != minimum:
        raise ArithmeticError("the recovered old clauses disagree with the articulation price")
    return word


def articulation_center(rows):
    from charged_quartet_cuts_on_expanding_sat_sources import majority_word

    rows = tuple(map(tuple, rows))
    try:
        return articulation_old_word(Counter(rows))
    except ValueError:
        return majority_word(rows)


def numbered_articulation_word(printed, repetitions):
    from merging_differently_trimmed_queries_on_twin_sat_sites import twin_numbered_word

    return twin_numbered_word(printed, repetitions, articulation_center)
