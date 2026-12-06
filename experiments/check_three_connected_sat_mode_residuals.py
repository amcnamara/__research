"""Check the physical grid, literal Horn obstruction, indexed deficit and signed residual law."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

import networkx as nx

from check_biconnected_two_port_sat_prices import primal, pure_residual
from check_numbered_words_at_two_underpriced_sat_roots import expected_clauses
from check_words_at_growing_physical_sat_matching_deficiency import signed_source
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from indexed_sat_prices_on_two_variable_separators import two_separator_word
from physical_sat_words_from_maximum_service_autarkies import (
    contained_autarky, maximum_service_assignment, service_autarky_old_word,
)
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import price_chart, repair_old
from sat_words_by_maximum_matching_deficiency import matching_core
from sat_words_from_articulation_prices_at_physical_conflict_roots import articulation_word
from three_connected_tiles_for_physical_sat_autarkies import competing_modes, modal_requests


def horn_obstructions(chart):
    # Extract contradicting signed subtriples from received primary rows independently of tile order.
    triples = Counter(tuple(sorted(t, key=abs)) for row in chart.primary for t in combinations(row, 3))
    disjoint = set()
    count = 0
    for triple in sorted(triples):
        names = set(map(abs, triple))
        if disjoint.isdisjoint(names) and min(triples[triple], triples[tuple(-v for v in triple)]) >= 2:
            count += 1
            disjoint.update(names)
    return count


def measured_body(q, *, seed=None):
    n = q*q
    groups = n//8
    requests = competing_modes(q)
    literal = regularize_pair_requests(requests).rows if seed is None else signed_source(requests, seed)
    counts = expected_clauses(literal)
    source = ConflictTreeSource(counts)
    chart = price_chart(source)
    graph = primal(chart)
    rows = chart.primary+chart.side
    assert len(counts) == len(literal) == 40*(n+groups)
    assert len({frozenset(map(abs, row)) for row in counts}) == len(counts)
    votes = Counter(lit for row in counts for lit in row)
    assert all(votes[-lit] and votes[lit]+votes[-lit] == 5 for lit in votes)
    assert pure_residual(rows) == rows
    assert named_two_sat(set(graph), [pair for row in rows for pair in combinations(row, 2)]) is None
    assert horn_obstructions(chart) == groups
    assert len(rows)-len(graph) == matching_core(rows)[0] == 2*n-groups
    if q == 3:
        assert nx.node_connectivity(graph) == 4
        cap = (len(chart.primary)+1).bit_length()-1
        for solve in (articulation_word, two_separator_word):
            try:
                solve(rows, limit=cap)
            except ValueError as exc:
                assert "exceeds" in str(exc)
            else:
                raise AssertionError("the four-connected input passed the incumbent cap")
    word = maximum_service_assignment(chart)
    held, residual = contained_autarky(rows, word)
    residual_graph = nx.Graph(edge for row in residual for edge in combinations(map(abs, row), 2))
    assert sorted(map(len, nx.connected_components(residual_graph))) == [12]*groups
    assert (len(residual), len(graph)-len(held), matching_core(residual)[0]) == (9*groups, 12*groups, 0)
    assert repair_old(source, chart, word)[1] == groups
    trace = []
    assert source.cost(service_autarky_old_word(counts, trace=trace)) == 0
    assert (trace[0].initial_loss, trace[0].local_deficiency) == (groups, 0)
    print("side, signed gauge, old clauses, axes, deficit, disjoint Horn obstructions, residual rows and axes",
          q, seed, len(counts), len(graph), len(rows)-len(graph), groups, len(residual), len(residual_graph),
          flush=True)


def protected_head(q):
    counts = expected_clauses(signed_source(modal_requests(q), 26190))
    source = ConflictTreeSource(counts)
    chart = price_chart(source)
    start = maximum_service_assignment(chart)
    held, residual = contained_autarky(chart.primary+chart.side, start)
    trace = []
    assert source.cost(service_autarky_old_word(counts, trace=trace)) == 0
    assert trace[0].initial_loss == repair_old(source, chart, start)[1] == 1
    assert matching_core(residual)[0] == 0 and source.cost(source.conflict_word(allow_residual=True)) == 1
    print("protected input, original rows, held axes and residual trace", q, len(counts), len(held), trace[0],
          flush=True)


if __name__ == "__main__":
    for side in (3, 4, 5, 8):
        measured_body(side)
        measured_body(side, seed=26190)
    for side in (3, 4):
        protected_head(side)
    assert Fraction(2**44, 360) > 41917500000
    assert Fraction(2**45, 720) > 41917500000
