"""Check the fixed-element LP against named words with ten-element regular minors."""

from itertools import product
import json
from pathlib import Path

from check_marked_cographic_prices_and_both_horn_head_words import marked_native_scores
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from excluded_normal_minors import dual_columns
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from marked_cographic_syndromes_on_antipodal_horn_regions import marked_cographic_word, signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns
from signed_regular_circuits_for_antipodal_horn_words import (
    integral_cost_feasible, labelled_tu_signing, marked_component, marked_regular_word, regular_nomination_word,
)
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


R10 = [1 << i for i in range(5)]+[sum(1 << ((i+j) % 5) for j in (-1,0,1)) for i in range(5)]
SEED = [(1,6,7),(1,2,8),(4,8,9),(3,4,7),(5,6,9)]


def r10_seed():
    price = signed_odd_price(SEED, [1]*5)
    columns = [price.columns[i] for i in range(1,10)]+[price.syndrome]
    rows = [sum(((col >> j) & 1) << i for i,col in enumerate(columns)) for j in range(5)]
    canonical = [sum(((col >> j) & 1) << i for i,col in enumerate(R10)) for j in range(5)]
    def span(basis):
        words = {0}
        for r in basis:
            words |= {x^r for x in words}
        return words
    # The same ten labels, with the choice of five vertex checks changed.
    assert span(rows) == span(canonical)
    def nongraphic(c):
        standard, rank = standard_columns(c)
        return graphic_edges(standard, rank) is None
    assert nongraphic(columns) and nongraphic(dual_columns(columns))
    assert marked_cographic_word(price) is None
    perfect = [w for w in product(range(2), repeat=9) if all(sum(w[i-1] for i in row) == 1 for row in SEED)]
    assert len(perfect) == 6
    word, missed, cost = marked_regular_word(price)
    assert tuple(word[i] for i in range(1,10)) in perfect and (missed, cost) == (0,5)
    return len(span(rows)), len(perfect)


def unsigned_price_error():
    costs = [3,3,2,2,3]
    price = signed_odd_price(SEED, costs)
    order = [6,1,7,8,3,5,9,2,4]
    weights = [price.weights[i] for i in order]
    labels, unsigned = marked_component([price.columns[v] for v in order]+[price.syndrome])
    assert labels == list(range(10))
    half_units = [0,0,0,1,2,1,1,-1,0]
    dual = [3,-3,-2,5,2]
    assert all(sum(a*b for a,b in zip(row[:-1], half_units)) == 2*row[-1] for row in unsigned)
    assert all(abs(sum(row[i]*y for row,y in zip(unsigned, dual))) <= w for i,w in enumerate(weights))
    assert sum(abs(v)*w for v,w in zip(half_units, weights)) == 20
    assert sum(row[-1]*y for row,y in zip(unsigned, dual)) == 10
    assert labelled_tu_signing(unsigned) != unsigned and marked_regular_word(price)[1:] == (0,13)
    return 10, 13


def seed_native():
    tables, _ = mandatory_requests(SEED)
    received, _ = switched(tables, 332897)
    work = table_rows(received)
    word, lost, _ = regular_nomination_word(signed_tables(work), rows=work)
    assert lost == loss(work, word) == 0
    return marked_native_scores(work, lost, 57291, 190903, regular=True)


def joined_limbs(pairs, *, hostile=False, quartet=False):
    targets = [0]*pairs+[R10[5]]*pairs
    if hostile:
        targets[pairs] = 3
    return limb_requests(targets, quartet=quartet)


def limb_requests(targets, *, quartet=False):
    # Label 1 is the same triple column in every limb. All other labels are private.
    top = 1
    blocks = []
    long_rows = []
    for target in targets:
        names = list(range(top+1, top+6))+[1]+list(range(top+6, top+10))
        top += 9
        blocks.append((names, target))
        for j in range(5):
            row = tuple(v for v,col in zip(names, R10) if col >> j & 1)
            assert len(row) == 4
            for slot in range(3):
                long_rows.append(tuple(-v if not (target >> j & 1) and k == slot else v
                                       for k,v in enumerate(row)))
    requests = []
    carries = []
    for a,b,c,d in long_rows:
        top += 1
        carries.append(top)
        requests.extend(((a,b,top), (-top,c,d)))
    if quartet:
        a,b,c = requests[0]
        requests.extend(((a,b,c),(-a,-b,c),(-a,b,-c),(a,-b,-c)))
    return requests, carries, blocks


def joined_case(pairs, *, hostile=False, quartet=False, native=False):
    rows, carries, blocks = joined_limbs(pairs, hostile=hostile, quartet=quartet)
    price = signed_odd_price(rows, [1]*len(rows))
    assert {v for v,w in price.weights.items() if not w} == set(carries)
    paid = sorted(price.weights.keys()-set(carries))
    original = [price.columns[v] for v in carries+paid]+[price.syndrome]
    standard, rank = standard_columns(original)
    free_rank = max(standard[:len(carries)]).bit_length()
    contracted = [col >> free_rank for col in standard[len(carries):]]
    labels, _ = marked_component(contracted)
    assert len(labels) == len(contracted) == 18*pairs+2
    assert price.syndrome and marked_cographic_word(price) is None
    # Delete the mark; contract all other limbs' private paid names. Every
    # limb, including the shared physical orientation, recovers R10 on its labels.
    by_name = dict(zip(paid, contracted[:-1], strict=True))
    for names, target in blocks:
        outside = [v for v in paid if v not in names]
        full = [by_name[v] for v in outside+names]+[contracted[-1]]
        reduced, _ = standard_columns(full)
        shift = max(reduced[:len(outside)], default=0).bit_length()
        local = [m >> shift for m in reduced[len(outside):]]
        assert local == R10+[target]
        if target == 3:
            order = [3,7]+[i for i in range(11) if i not in (3,7)]
            minor, _ = standard_columns([local[j] for j in order])
            assert {m >> 2 for m in minor[2:]} == set(range(1,8))
    planted = {v: 0 for v in paid}
    for names, target in blocks:
        planted.update({names[j]: 1 for j in range(5) if target >> j & 1})
    for a,b,h in rows[:2*len(carries):2]:
        number = (planted[abs(a)] ^ (a < 0))+(planted[abs(b)] ^ (b < 0))
        assert number <= 1
        planted[h] = 1-number
    assert sum(sum(planted[abs(v)] ^ (v < 0) for v in row) != 1 for row in rows) == int(quartet)
    out = marked_regular_word(price)
    if hostile:
        assert out is None
        return (len(rows), len(labels), "Fano target on a satisfiable input"), None
    word, lost, optimum = out
    assert lost == int(quartet) and optimum == 9*pairs
    assert sum(word[v] != price.baseline[v] for v in paid) >= 3*pairs
    tables, _ = mandatory_requests(rows)
    received, _ = switched(tables, 648012+pairs)
    work = table_rows(received)
    word, d, stats = regular_nomination_word(signed_tables(work), rows=work)
    assert loss(work, word) == d == lost
    saved = marked_native_scores(work, lost, 537803 if quartet else 537817, 190903, regular=True) if native else None
    return (pairs, len(rows), len(carries), len(labels), rank-free_rank, optimum, len(work), stats, d), saved


def fallback_checks():
    # With fixed budget and a single kept column the exact projection test
    # must distinguish adjacent integer thresholds, skipped names and bad signs.
    checks = 0
    for a,b,c in product((-1, 0, 1), (1,2), (-1,1)):
        for cap in range(3):
            assert integral_cost_feasible([[a,c]],[b],[0],cap) == (a != 0 and cap >= b)
            checks += 1
    return checks


if __name__ == "__main__":
    print("Five positive triples, signed row span and all nine-site witnesses", r10_seed())
    print("Unsigned relaxation and certified marked price on the same received clauses", unsigned_price_error())
    print("Adjacent exact capacity and support thresholds", fallback_checks())
    archive = json.loads(Path(__file__).with_name("regular_r10_horn_native_words.json").read_text())
    seed = seed_native()
    assert seed == archive["five_requests"]
    print("Five-request input through both literal layouts", [(x["clauses"], x["unsatisfied"]) for x in seed.values()])
    for tag, quartet in (("regular", False), ("quartet", True)):
        stats, got = joined_case(1, quartet=quartet, native=True)
        assert got == archive[tag]
        print("Coupled paid R10 limbs, genuine signed words", tag, stats,
              [(x["clauses"], x["unsatisfied"]) for x in got.values()])
    for pairs in (2,5,9):
        print("Connected regular component with many paid corrections", joined_case(pairs)[0])
    print("Opposite signing on the same long scopes and a named Fano minor", joined_case(2, hostile=True)[0])
