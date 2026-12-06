"""Backtrace ordinary SAT words and test one connected proper-five source at nonconstant deficit."""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx

from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource, conflict_triangle_words
from sat_words_by_maximum_matching_deficiency import deficiency_word, matching_core, normalize


def check_ordinary_words():
    rng = Random(65593)
    log = Counter()
    tested = accepted = 0

    def verify(rows, words):
        nonlocal tested, accepted
        actual = deficiency_word(rows, counts=log)
        expected = any(all(any(word[abs(lit)-1] ^ (lit < 0) for lit in row) for row in rows)
                       for word in words)
        assert (actual is not None) == expected
        if actual is not None:
            assert all(any(actual[abs(lit)] ^ (lit < 0) for lit in row) for row in rows)
        tested += 1
        accepted += expected

    binary = [(1,), (-1,), (2,), (-2,)] + list(product((-1, 1), (-2, 2)))
    for mask in range(1 << len(binary)):
        verify([row for i, row in enumerate(binary) if mask >> i & 1], product((0, 1), repeat=2))
    for size in range(3, 9):
        assignments = tuple(product((0, 1), repeat=size))
        for i in range(200):
            rows = []
            for _ in range(rng.randrange(3*size+6)):
                scope = rng.sample(range(1, size+1), rng.randint(1, min(4, size)))
                rows.append(tuple(v*rng.choice((-1, 1)) for v in scope))
            if i % 11 == 0:
                rows.extend([(1, 1, -1)] + rows[:1])
            if i % 31 == 0:
                rows.append(())
            verify(rows, assignments)
    tight = [(1, 2, 3), (1, -2, -3), (2, -3), (-2, 3)]
    tight.extend((-1, *row) for row in ((4, 5, 6), (4, -5, -6), (-4, 5, -6), (-4, -5, 6)))
    previous = log["tight"]
    verify(tight, product((0, 1), repeat=6))
    assert log["tight"] == previous + 1 and set(log) == {"pure", "outside", "matched", "singular", "tight", "branches"}
    try:
        deficiency_word(tight, limit=1)
    except ValueError:
        pass
    else:
        raise AssertionError("a two-defect input exceeded the allowed work")
    return tested, accepted, dict(log)


def chain_requests(dense, neutral):
    """Use incidence tiles of 5 cells on 4 roots or 4 on 4, with two unmarked ports switched."""
    sizes = [5]*dense + [4]*neutral
    tiles = [[[4*j+r for r in range(4)] for _ in range(size)] for j, size in enumerate(sizes)]
    for left, right in zip(tiles, tiles[1:]):
        left[0][2], right[1][3] = right[1][3], left[0][2]
    use = Counter()
    requests = []
    for tile in tiles:
        for i, row in enumerate(tile):
            singles = []
            for r, root in enumerate(row):
                name = 2*root + 1
                if i == r:
                    double = (name, name+1)
                elif i == 4 and r == 0:
                    double = (-name, -name-1)
                else:
                    singles.append(-(name + use[root] % 2))
                    use[root] += 1
            requests.append((*singles, *double))
    return tuple(requests)


def signed_source(requests, seed):
    rng = Random(seed)
    old = regularize_pair_requests(requests).rows
    sites = sorted({abs(v) for row in old for v in row})
    names = dict(zip(sites, rng.sample(sites, len(sites)), strict=True))
    for v in sites:
        names[v] *= rng.choice((-1, 1))
    renamed = [tuple(names[abs(lit)] * (1 if lit > 0 else -1) for lit in row) for row in old]
    rng.shuffle(renamed)
    return renamed


def chain_control(dense, neutral, seed):
    requests = chain_requests(dense, neutral)
    assert max(Counter(abs(lit) for row in requests for lit in row).values()) <= 4
    old = signed_source(requests, seed)
    source = ConflictTreeSource(Counter(old))
    chart = compile_conflict_components(source)
    incidence = nx.Graph((~i, j) for i, parts in chart.scopes.items() for j in parts)
    assert nx.is_connected(incidence)
    assert chart.deficits() == (dense, dense) and len(chart.primary) == 5*dense + 4*neutral
    assert matching_core(normalize(chart.primary + chart.side))[0] == dense
    counts = Counter()
    limit = (len(chart.primary)+1).bit_length()-1
    if dense <= limit:
        word = source.conflict_model(counts=counts)
        assert source.cost(word) == 0
    else:
        try:
            source.conflict_model()
        except ValueError as reason:
            assert "exceeds" in str(reason)
        else:
            raise AssertionError("an overbudget chain was accepted before fallback")
        assert source.cost(source.conflict_word()) == 0
    prior = source.fit().loss
    print("active cells, physical deficit, indexed old rows, previous loss, logarithmic budget, operations:",
          len(chart.primary), dense, len(old), prior, limit, dict(counts), flush=True)
    return old


def native_control(old):
    rng = Random(8713)
    frames, tests, colors = triangle_inventory(old, 711)
    raw = ordinary_rows(tuple(enumerate(frames)))
    sites = {abs(v) for row in raw for v in row}
    flips = {v for v in sorted(sites) if rng.randrange(2)}
    raw = [tuple(-lit if abs(lit) in flips else lit for lit in row) for row in raw]
    print("received triangle stars, supported tests, index colors:", len(frames), tests, colors, flush=True)
    for decorated in (False, True):
        _, _, packets = print_native(raw, decorated)
        printed = [row[::-1] for packet in packets for row in packet]
        rng.shuffle(printed)
        result = conflict_triangle_words(printed)
        assert result is not None and result.length == 1 and result.old_loss == result.shared_cost == 0
        assert result.costs == tuple(literal_score(printed, word) for word in result.words) == (0, 0)
        print("literal rows, inferred length, two costs:", len(printed), result.length, result.costs, flush=True)


if __name__ == "__main__":
    print("truth-table comparisons, satisfiable ordinary inputs, operations:", check_ordinary_words(), flush=True)
    for k in (1, 2, 4, 6):
        old = chain_control(k, 2**k, 3989+k)
        if k == 2:
            native_control(old)
    chain_control(12, 0, 3991)
    boundary = ConflictTreeSource(Counter(regularize_pair_requests(physical_six()).rows))
    compiled = compile_conflict_components(boundary)
    counts = Counter()
    assert compiled.deficits() == (1, 1) and boundary.conflict_model(counts=counts) is None
    assert boundary.cost(boundary.conflict_word()) == 1
    print("unsatisfiable six-use boundary, binary clauses, exact operations:",
          len(compiled.primary), len(compiled.side), dict(counts), flush=True)
