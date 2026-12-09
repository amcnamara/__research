"""Exhaustive local color tables and received cubic and mixed SAT comparisons."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random
import sys

from affine_component_profiles_for_three_shore_sat_matchings import (
    color_profile, component_edges, component_matching, lift_affine_tables, profile_table,
)
from check_compact_sat_words_from_four_row_cores import received_trace
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows, projection, rainbow_word
from three_shore_sat_matching_by_independent_color_parities import (
    compact_matching_word, parity_basis, ranked_matching, select_on_chart,
)


def linked_cells(k, *, cubic=True, negative=False):
    if k < 3 or (not cubic and k % 3):
        raise ValueError("mixed cells are joined in threes")
    width = 9 if cubic else 7
    rows, ports = [], []
    for i in range(k):
        offset = i * width
        def edge(x, y):
            e = len(rows)
            rows.append([offset+x, offset+y, offset+x])
            return e
        for x in range(3):
            for y in range(3):
                if (x, y) not in ((0, 0), (1, 1)):
                    edge(x, y)
        local = []
        for j in range(2):
            if cubic:
                h = 3+3*j
                left, right = edge(j, h), edge(h, j)
                for a in range(3):
                    for b in range(3):
                        if (a, b) != (0, 0):
                            edge(h+a, h+b)
            else:
                h = 3+2*j
                left = edge(j, h)
                edge(h, h)
                edge(h, h+1)
                opposite = edge(h+1, h+1)
                right = edge(h+1, j)
                if negative and j == 0 and i % 3 == 0:
                    right = opposite
            if cubic and (i >> j) & 1:
                left, right = right, left
            local.append((left, right))
        ports.append(local)
    for i in range(k):
        for j in range(2):
            nxt = (i+1) % k if cubic or j else 3*(i//3)+(i+1)%3
            a, b = ports[i][j][1], ports[nxt][j][0]
            rows[a][2], rows[b][2] = rows[b][2], rows[a][2]
    return width*k, tuple(map(tuple,rows))


def ranks(q, triples):
    result = []
    for a, b in combinations(range(3), 2):
        match, allowed = projection(triples, range(len(triples)), a, b)
        assert len(match) == q and len(allowed) == len(triples)
        global_basis, consistent = parity_basis(triples, allowed, a, b)
        parts = component_edges(triples, allowed, a, b)
        local = [len(parity_basis(triples, part, a, b)[0]) for part in parts]
        result.append((len(global_basis), len(parts), max(local), consistent))
    return result


def all_balanced_tables():
    census = Counter()
    edges = set(range(9))
    for red in combinations(range(9), 3):
        for green in combinations(sorted(edges-set(red)), 3):
            triples = [(e//3, e%3, 0 if e in red else 1 if e in green else 2) for e in range(9)]
            expected = Counter(color_profile(triples, [3*i+j for i,j in enumerate(p)], 2)
                               for p in permutations(range(3)))
            basis = parity_basis(triples, edges, 0, 1)[0]
            table, trials = profile_table(triples, edges, 0, 1, basis)
            assert table.keys() == expected.keys() and trials <= 8**len(basis)
            for mask, lift in table.items():
                assert len(lift) == 3 and mask == color_profile(triples, lift, 2)
                assert all(len({triples[e][s] for e in lift}) == 3 for s in (0, 1))
            status, witness = lift_affine_tables([table], 3)
            if status == "perfect":
                assert 7 in expected and witness == table[7]
            else:
                assert status == "nonaffine"
            census[7 in expected, status] += 1
    missing = [(i,j,z) for i, row in enumerate(((0,0,1),(2,2,0),(1,1,2))) for j,z in enumerate(row)]
    denied = component_matching(3, missing)
    assert denied.status == "nonaffine" and denied.selection is None
    assert ranked_matching(3, missing).status == "infeasible"
    print("1,680 balanced tables, 10,080 projected matchings and three-point control", dict(census))


def growing_ranks():
    for k in (4, 5, 8, 17, 24, 36):
        q, triples = linked_cells(k)
        info = ranks(q, triples)
        assert [i[:2] for i in info] == [(2*k-2,k),(8*k-2,7*k),(k-1,1)]
        assert info[0][2] == 2 and all(row[3] for row in info)
        current = component_matching(q, triples)
        assert current.status == "perfect" and current.rank == 2
        if k >= 24:
            prior = ranked_matching(q, triples)
            assert prior.status == "rank cap" and prior.rank == k-1
    for k, negative in product((3, 6, 12, 24), (False, True)):
        q, triples = linked_cells(k, cubic=False, negative=negative)
        info = ranks(q, triples)
        assert info[0] == (5*k//3-1, k, 2, not negative)
        assert min(row[0] for row in info) >= 2*k//3
        current = component_matching(q, triples)
        assert current.status == ("infeasible" if negative else "perfect")
        if not negative:
            assert rainbow_word(triples, q) is None
    print("42 global ranks including all three projections on 14 connected hosts")


def mixed_minimum():
    q, triples = linked_cells(3, cubic=False, negative=True)
    local = triples[:17]
    endpoint_masks = [sum(1 << e for e,t in enumerate(local) if t[s] == name)
                      for s in (0,1) for name in range(7)]
    perfect = []
    for mask in range(1 << 17):
        cost = sum((mask & row).bit_count() != 1 for row in endpoint_masks)
        assert cost != 1
        if cost == 0:
            perfect.append(mask)
    assert len(perfect) == 6
    best = 3*q
    for a,b,c in product(perfect, repeat=3):
        mask = a | (b << 17) | (c << 34)
        totals = Counter(t[2] for e,t in enumerate(triples) if mask >> e & 1)
        best = min(best, sum(totals[v] != 1 for v in range(q)))
    assert best == 2
    print("131,072 local selections and 216 compatible triples of matchings give exact negative loss", best)


def compact_case(k, seed, native):
    q, triples = linked_cells(k)
    rows, _ = transformed(printed_rows(q, [(y,z,x) for x,y,z in triples]), Random(25401+seed))
    model = RainbowSource(rows)
    prior = ranked_matching(q, model.triples)
    assert prior.status == "rank cap" and prior.rank == k-1
    assert rainbow_word(model.triples, q) is None
    decision, word = compact_matching_word(rows, solver=component_matching)
    assert decision.rank == 2 and literal_score(rows, word) == 0
    old = model.source.robust_word().word
    score = literal_score(rows, old)
    assert 16*score > len(rows)
    print("compact size, rows, trials, old raw flow and new cost", k, len(rows), decision.trials, score, 0,
          flush=True)
    if native:
        for d in (False, True):
            old_full, new_full = complete_native(rows, old, d), complete_native(rows, word, d)
            assert old_full[2] == score and new_full[2] == 0
            print("direct complete layouts", d, old_full, new_full, flush=True)
        trace = received_trace(model.source, Random(125182), core_weight=3, supplied_old=word)
        print("supported folded rows, reused names, two scores", trace, flush=True)


def physical(negative):
    q, triples = linked_cells(3, cubic=False, negative=negative)
    rows, copies = regularize_five(matching_image((tuple(range(q)),)*3, triples).rows())
    del copies
    assert len(rows) == 2254500
    rows, naming = transformed(rows, Random(185310+negative))
    del naming
    chart, _, old_word, old_price = low_loss_word(rows)
    assert old_price == boolean_score(rows, old_word)
    for d in (False, True):
        score = complete_native(rows, old_word, d)
        assert score[2] == old_price
        print("regular prior", negative, score, flush=True)
    previous, _ = select_on_chart(chart)
    decision, selected = select_on_chart(chart, solver=component_matching)
    print("regular previous and new", negative, previous.status, previous.rank,
          decision.status, decision.rank, decision.trials, flush=True)
    if negative:
        assert decision.status == previous.status == "infeasible" and selected is None
        assert old_price >= 30
    else:
        assert decision.status == previous.status == "perfect"
        word, cost = chart.extend(selected)
        assert cost == boolean_score(rows, word) == 0
        for d in (False, True):
            score = complete_native(rows, word, d)
            assert score[2] == 0
            print("regular lifted", score, flush=True)


if __name__ == "__main__":
    chosen = set(sys.argv[1:] or ("finite","compact","positive","negative"))
    if "finite" in chosen:
        all_balanced_tables()
        growing_ranks()
        mixed_minimum()
    if "compact" in chosen:
        compact_case(24, 2, native=True)
        compact_case(36, 0, native=False)
    if "positive" in chosen:
        physical(False)
    if "negative" in chosen:
        physical(True)
