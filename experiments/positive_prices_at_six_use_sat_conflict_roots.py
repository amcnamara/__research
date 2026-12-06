"""Represent the optimized physical loss at every connected six-use root."""

from collections import Counter, defaultdict
from functools import partial
from itertools import combinations

import networkx as nx
from networkx.utils import UnionFind

from ordinary_sat_from_five_neighbor_conflict_components import (
    compatible, compile_conflict_components, residual_literals,
)
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import true_at


def priced_literals(graph, start, *, doubled=True, masks=False, allow_residual=True):
    if len(graph) > 6 or not nx.is_connected(graph) or not nx.is_bipartite(graph):
        raise ValueError("expected one connected bipartite component of at most six terms")
    colors = nx.bipartite.color(graph)
    constraints = []
    degree = sorted(dict(graph.degree()).values())
    if len(graph) == 1:
        last = start+1
        labels = {next(iter(graph)): last}
    elif degree == [2, 2, 3, 3, 3, 3]:
        # K3,3 with one edge missing. Its degree-two endpoints may coexist.
        c, z = sorted(v for v in graph if graph.degree(v) == 2)
        p, n = start+1, start+2
        labels = {v: p if colors[v] == colors[c] else n for v in graph}
        labels[c], labels[z] = -n, -p
        constraints.extend([(-p, -n)] * (2 if doubled else 1))
        last = n
    elif degree in ([2]*6, [2, 2, 2, 2, 3, 3]) and nx.is_biconnected(graph):
        labels, constraints, last = residual_literals({v: set(graph[v]) for v in graph}, start)
        constraints = list(constraints)
    else:
        # Each block is a complete bipartite graph. A cut-vertex selector may be turned off.
        blocks = sorted((sorted(part) for part in nx.biconnected_components(graph)))
        memberships = {v: [] for v in graph}
        for axis, block in enumerate(blocks, start+1):
            shores = sum(colors[v] for v in block)
            if graph.subgraph(block).number_of_edges() != shores*(len(block)-shores):
                raise ArithmeticError("unclassified six-port block")
            for v in block:
                memberships[v].append(axis if colors[v] else -axis)
        last = start+len(blocks)
        labels = {}
        for v, axes in memberships.items():
            if len(axes) == 1:
                labels[v] = axes[0]
            else:
                last += 1
                labels[v] = last
                constraints.extend((-last, axis) for axis in axes)
    if masks:
        for v, literal in labels.items():
            last += 1
            constraints.append((-last, literal))
            labels[v] = last
    return labels, tuple(constraints), last


def price_chart(source, *, doubled=True, masks=False):
    return compile_conflict_components(source, allow_residual=True,
                                       local_encoder=partial(priced_literals, doubled=doubled, masks=masks))


def repair_old(source, chart, model):
    """Keep each one-site mixed root's chosen orientation and a maximal-size compatible service elsewhere."""
    physical = {}
    for root, cells, auxiliary in chart.components:
        terms = {i: chart.terms[i][root] for i in cells}
        signed = {lit for term in terms.values() for lit in term}
        if not auxiliary and len(signed) == 2 and all(-lit in signed for lit in signed):
            # The unmasked complete bipartite block has one axis and no auxiliary rows.
            i = min(cells)
            lit, = terms[i]
            physical[abs(lit)] = int(true_at(chart.labels[i][root], model)) ^ (lit < 0)
            continue
        active = sorted(i for i in cells if true_at(chart.labels[i][root], model))
        for size in range(len(active), -1, -1):
            selected = next((part for part in combinations(active, size)
                             if all(compatible(terms[i], terms[j]) for i, j in combinations(part, 2))), None)
            if selected is not None:
                for i in selected:
                    for lit in terms[i]:
                        v, value = abs(lit), int(lit > 0)
                        if physical.setdefault(v, value) != value:
                            raise ArithmeticError("selected components disagree on a physical site")
                break
    return source.complete({v: physical.get(v, 0) for v in source.singletons})


def optimized_old_word(counts, *, prior=False, log_multiplier=1):
    """Optimize the received ordinary multiset and emit a complete old word at the checked budget."""
    from maxsat_words_at_bounded_indexed_matching_deficiency import optimum_word
    from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource

    if type(log_multiplier) is not int or log_multiplier < 0:
        raise ValueError("expected a nonnegative integer logarithmic multiplier")
    source = ConflictTreeSource(counts)
    chart = compile_conflict_components(source, allow_residual=True) if prior else price_chart(source)
    limit = log_multiplier*((len(chart.primary)+1).bit_length()-1)
    rows = chart.primary+chart.side
    regions = UnionFind()
    for row in rows:
        regions.union(*map(abs, row))
    pieces = defaultdict(list)
    for row in rows:
        pieces[regions[abs(row[0])]].append(row)
    ordinary = {}
    optimum = 0
    for piece in pieces.values():
        local, loss = optimum_word(piece, limit=limit)
        ordinary.update(local)
        optimum += loss
    word, actual = repair_old(source, chart, ordinary)
    if not prior and actual != optimum:
        raise ArithmeticError("repaired physical score disagrees with the indexed optimum")
    return word


def priced_center(rows):
    from charged_quartet_cuts_on_expanding_sat_sources import majority_word

    rows = tuple(map(tuple, rows))
    try:
        return optimized_old_word(Counter(rows))
    except ValueError:
        return majority_word(rows)


def numbered_priced_character_word(printed, repetitions):
    from odd_right_characters_from_recovered_signed_sat_domains import numbered_domain_character_word

    return numbered_domain_character_word(printed, repetitions, old_word=priced_center)
