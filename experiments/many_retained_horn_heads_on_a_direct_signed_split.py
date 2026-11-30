"""Recover a coherent or shore-dependent nomination policy from a directly split signed ring."""

from collections import defaultdict
from itertools import product

import networkx as nx

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from one_positive_seed_in_the_signed_sat_ring import heads_for_word, policy_for_heads, read_split
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


ONE = sum(1 << x for x in range(8) if x.bit_count() == 1)
TWO = sum(1 << x for x in range(8) if x.bit_count() == 2)


def cubic_work(side, *, opposed=False):
    if side < 3:
        raise ValueError("a cubic square torus needs side at least three")
    def edge(i, j, k):
        return 1+3*((i % side)*side+(j % side))+k
    rows = []
    for i, j in product(range(side), repeat=2):
        a = tuple(edge(i, j, k) for k in range(3))
        b = (edge(i, j, 0), edge(i-1, j, 1), edge(i, j-1, 2))
        for scope, allowed in ((a, ONE), (b, TWO if opposed else ONE)):
            rows.extend(literal_row(scope, x) for x in range(8) if not (allowed >> x & 1))
    return tuple(rows)


def shore_heads(layer, counts):
    work, owner, padding = read_split(layer.old)
    tables = signed_tables(work)
    if set(tables.values()) != {ONE}:
        raise ValueError("two-shore policy expects exactly one at every restored scope")
    ends = defaultdict(list)
    for scope in sorted(tables):
        for v in scope:
            ends[v].append(scope)
    graph = nx.Graph()
    for v, near in sorted(ends.items()):
        if len(near) != 2 or graph.has_edge(*near):
            raise ValueError("the two-shore comparison expects simple cubic adjacency")
        graph.add_edge(*near, site=v)
    coloring = nx.bipartite.color(graph)
    left = {v for v in graph if coloring[v] == coloring[min(graph)]}
    first = nx.bipartite.maximum_matching(graph, left)
    remaining = graph.copy()
    remaining.remove_edges_from((v, first[v]) for v in left)
    second = nx.bipartite.maximum_matching(remaining, left)
    if len(first) != len(graph) or len(second) != len(graph):
        raise ArithmeticError("the cubic graph lost a matching")
    selected = {s: graph[s][first[s] if s in left else second[s]]["site"] for s in graph}
    first_sites = {graph[s][first[s]]["site"] for s in left}
    base_word = {p: int(v in first_sites) for p, v in owner.items()} | dict.fromkeys(padding, 0)
    required = set()
    for row in layer.old:
        if all(v > 0 for v in row):
            scope = tuple(sorted(owner[p] for p in row))
            required.add(next(p for p in row if owner[p] == selected[scope]))
    if len(required) != len(graph):
        raise ArithmeticError("expected an actual positive root at every cubic vertex")
    heads = heads_for_word(layer.old, base_word, required)
    policy = policy_for_heads(layer, counts, heads, base_word)
    return required, policy, len(graph)


def rounded_split_work(work, word):
    """Round each signal cycle of the direct printer in its original logical naming."""
    sums = defaultdict(list)
    for j, row in enumerate(work):
        for i, v in enumerate(row):
            sums[abs(v)].append(word[3*j+i+1])
    return {v: int(2*sum(bits) > len(bits)) for v, bits in sums.items()}


def lift_split_work(work, word):
    n = 3*len(work)
    value = {3*j+i+1: word[abs(v)] for j, row in enumerate(work) for i, v in enumerate(row)}
    value.update(dict.fromkeys(range(n+1, 2*n+1), 0))
    return value
