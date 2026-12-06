"""Price connected C6 and domino sources and decode the forced physical words."""

from collections import Counter
from itertools import product

import networkx as nx

from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six
from essential_cycle_terms_on_punctured_physical_sat_sources import cyclic_requests
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import true_at


def read_requests(requests):
    return ConflictTreeSource(Counter(regularize_pair_requests(requests).rows))


def puncture():
    rows = physical_six()
    full = read_requests(rows)
    assert full.conflict_model(allow_residual=True) is None
    small = read_requests(rows[1:])
    completion = small.conflict_model(allow_residual=True)
    assert completion is not None
    assert not any(true_at(lit, completion) for lit in rows[0][:3])
    allowed = []
    for distance in (1, 3):
        choices = [bits for bits in product((0, 1), repeat=6)
                   if bits[0] == bits[1] == 1 and bits[distance] == bits[(distance+1) % 6] == 0]
        allowed.append(len(choices))
    assert allowed == [0, 4]
    return len(full.rows), len(small.rows), allowed


def physical_control(forced, neutral, bad):
    requests, forced_cells = cyclic_requests(forced, neutral, incompatible=bad)
    source = read_requests(requests)
    assert max(Counter(abs(v) for row in requests for v in row).values()) <= 4
    _, equations = source.aligned_system()
    assert max(Counter(abs(v) for row in equations.values() for v in row).values()) == 6
    chart = compile_conflict_components(source, allow_residual=True)
    assert nx.is_connected(nx.Graph((~i, j) for i, parts in chart.scopes.items() for j in parts))
    ranks = chart.local_cycle_ranks()
    actual = Counter(len(side) for (_, _, side), r in zip(chart.components, ranks, strict=True) if r)
    assert actual == Counter({4: neutral//2, 6: forced + (neutral+1)//2})
    assert max(ranks) == 1 and chart.deficits() == (2*forced+1, 2*forced+1)
    counts = Counter()
    word = source.conflict_model(allow_residual=True, counts=counts)
    if bad:
        assert word is None
        deleted = {second for _, second in forced_cells}
        witness = read_requests([row for i, row in enumerate(requests) if i not in deleted])
        partial = witness.conflict_model(allow_residual=True)
        assert partial is not None
        full, price = source.complete({v: partial.get(v, 0) for v in source.singletons})
        assert price == source.cost(full) == forced
    else:
        assert word is not None and source.cost(word) == 0
        for pair in forced_cells:
            for i in pair:
                row = requests[i]
                assert not any(true_at(lit, word) for lit in row[:3])
                assert all(true_at(lit, word) for lit in row[3:])
    old_cost = source.cost(source.conflict_word())
    assert old_cost > 0
    print("forced units, neutral units, incompatible, actual/request deficit, direct domino excess, "
          "old rows, exact optimum, prior reader, operations:",
          forced, neutral, bad, chart.deficits(), neutral//2, len(source.rows), forced if bad else 0,
          old_cost, dict(counts), flush=True)
    return source.rows


if __name__ == "__main__":
    print("original and punctured source rows, compatible assignments at distances one and three:",
          puncture(), flush=True)
    for forced, neutral in ((1, 15), (2, 16), (3, 64)):
        for bad in (False, True):
            physical_control(forced, neutral, bad)
