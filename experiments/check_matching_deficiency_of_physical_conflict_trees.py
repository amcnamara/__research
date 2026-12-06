"""Exhaust local physical conflicts, constrained words, and every row subfamily in small examples."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from check_one_unmatched_aligned_cell_on_the_guarded_sat_template import split_occurrences
from check_physical_sat_words_on_the_235_and_404_clause_sources import seven_atom_template
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from ordinary_sat_from_five_neighbor_conflict_components import (
    compile_conflict_components, matching_deficit, tree_literals,
)
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import FiveNeighborSource, true_at


def word_passes(rows, bits):
    return all(any(true_at(lit, bits) for lit in row) for row in rows)


def all_small_components():
    connected = selections = valuations = 0
    for size in range(1, 6):
        vertices = tuple(range(size))
        all_edges = tuple(combinations(vertices, 2))
        for mask in range(1 << len(all_edges)):
            g = nx.Graph()
            g.add_nodes_from(vertices)
            g.add_edges_from(e for k, e in enumerate(all_edges) if mask >> k & 1)
            if not nx.is_connected(g) or not nx.is_bipartite(g):
                continue
            labels, constraints, n = tree_literals(g, 0)
            assert len(constraints) == n-1
            forest = nx.Graph()
            forest.add_nodes_from(range(1, n+1))
            forest.add_edges_from(tuple(map(abs, e)) for e in constraints)
            assert nx.is_tree(forest)
            truth_masks = []
            for assignment in product((0, 1), repeat=n):
                bits = dict(enumerate(assignment, 1))
                if word_passes(constraints, bits):
                    truth_masks.append(sum(1 << v for v in vertices if true_at(labels[v], bits)))
                valuations += 1
            for requested in range(1 << size):
                possible = not any(requested >> i & requested >> j & 1 for i, j in g.edges)
                actual = any(t & requested == requested for t in truth_masks)
                assert actual == possible
                selections += 1
            connected += 1
    cycle = nx.cycle_graph(6)
    try:
        tree_literals(cycle, 0)
    except ValueError as reason:
        assert "no pendant or false twin" in str(reason)
    else:
        raise AssertionError("accepted the six-cycle as a pendant/twin component")
    return connected, selections, valuations


def subset_deficiency(rows):
    largest = 0
    for mask in range(1, 1 << len(rows)):
        neighbors = {v for i, row in enumerate(rows) if mask >> i & 1 for v in row}
        largest = max(largest, mask.bit_count() - len(neighbors))
    return largest


def small_source(seed):
    rng = Random(seed)
    aliases = {}
    for r in range(4):
        other = [i for i in range(5) if i % 4 != r]
        rng.shuffle(other)
        aliases.update({(i, r): j % 2 for j, i in enumerate(other)})
    requests = []
    # Five occurrences in each of four coherent roots. Their actual aliases
    # can realize both connected and disconnected signed incompatibilities.
    for i in range(5):
        anchor = i % 4
        singles = []
        for r in range(4):
            name = 2*r + 1
            sign = rng.choice((-1, 1))
            if r == anchor:
                double = sign*name, sign*(name+1)
            else:
                singles.append(sign*(name + aliases[i, r]))
        requests.append((*singles, *double))
    assert max(Counter(abs(v) for row in requests for v in row).values()) <= 4
    return FiveNeighborSource(Counter(regularize_pair_requests(requests).rows))


def whole_words():
    accepted = subset_tests = physical_scores = strict = 0
    for seed in range(48):
        source = small_source(seed)
        chart = compile_conflict_components(source)
        first, second = chart.deficits()
        assert first == second <= 1
        strict += (first == 0)
        primary = list(chart.scopes.values())
        ordinary = [tuple(map(abs, row)) for row in chart.primary + chart.side]
        assert subset_deficiency(primary) == subset_deficiency(ordinary) == first
        subset_tests += 2**len(primary) + 2**len(ordinary)
        n = max(v for row in ordinary for v in row)
        for sample in range(30):
            rng = Random((seed+1)*13457 + sample)
            bits = {v: rng.randrange(2) for v in range(1, n+1)}
            if not word_passes(chart.primary + chart.side, bits):
                continue
            old, loss = source.complete(chart.physical_bits(bits))
            assert source.cost(old) == loss == 0
            physical_scores += len(source.rows)
            accepted += 1
    return accepted, subset_tests, physical_scores, strict


def advanced_source():
    rows = seven_atom_template()
    source = FiveNeighborSource(Counter(regularize_pair_requests(split_occurrences(rows, 22)).rows))
    chart = compile_conflict_components(source)
    raw = matching_deficit({i: tuple(map(abs, row)) for i, row in source.aligned_system()[1].items()})
    values = chart.deficits()
    assert raw == 23 and values[0] == values[1] <= raw
    return raw, values, len(chart.primary), len(chart.side)


def physical_six_cycle():
    requests = []
    for i in range(6):
        sign = (-1)**i
        requests.append((7+3*i, 8+3*i, 9+3*i, sign*(1+i), sign*(1+(i+1) % 6)))
    source = FiveNeighborSource(Counter(regularize_pair_requests(requests).rows))
    assert max(Counter(abs(v) for row in requests for v in row).values()) == 2
    roots, rows = source.aligned_system()
    assert max(Counter(abs(v) for row in rows.values() for v in row).values()) == 6
    try:
        compile_conflict_components(source)
    except ValueError as reason:
        assert "no pendant or false twin" in str(reason)
    else:
        raise AssertionError("accepted a literal cycle of six pairwise conflicts")
    assert source.fit().loss == 0
    return len(source.rows)


if __name__ == "__main__":
    print("connected labeled graphs, all term selections, ordinary-word tests:", all_small_components())
    print("decoded words, compared subfamilies, literal old scores, strict improvements:", whole_words())
    print("235 ordinary projection, physical and compiled deficiencies, primary and auxiliary rows:", advanced_source())
    print("old rows in the satisfiable six-cycle boundary:", physical_six_cycle())
