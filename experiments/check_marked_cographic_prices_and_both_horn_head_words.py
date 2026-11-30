"""Compare marked cut prices with complete odd fibers, then replay the two literal printers."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

import networkx as nx

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices, native_from_selected
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from excluded_normal_minors import dual_columns
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from independent_separating_parities_for_two_scope_sat import read_scopes
from marked_cographic_syndromes_on_antipodal_horn_regions import (
    cographic_nomination_word, marked_cographic_word, signed_odd_price,
)
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import acquire_regional_horn_heads, split_work
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def exact_costs():
    rng = Random(940370)
    checks = Counter()
    for _ in range(640):
        size = rng.randint(2, 7)
        requests = [tuple(rng.choice((-1, 1))*rng.randint(1, size) for _ in range(3))
                    for _ in range(rng.randint(1, 10))]
        costs = [rng.randint(1, 4) for _ in requests]
        price = signed_odd_price(requests, costs)
        solution = marked_cographic_word(price)
        optimum = None
        for bits in product(range(2), repeat=size):
            totals = [sum(bits[abs(v)-1] ^ (v < 0) for v in row) for row in requests]
            if not all(n % 2 for n in totals):
                continue
            target = sum(c for n,c in zip(totals, costs) if n == 3)
            changed = sum(price.weights[v] for v,b in price.baseline.items() if bits[v-1] != b)
            assert 2*target == price.baseline_total+changed-price.request_total
            optimum = target if optimum is None else min(optimum, target)
            checks["odd atoms"] += 1
        if solution is not None:
            word, lost, weight = solution
            counts = [sum(word[abs(v)] ^ (v < 0) for v in row) for row in requests]
            assert all(n % 2 for n in counts)
            assert optimum == lost == sum(c for n,c in zip(counts, costs) if n == 3)
            assert price.baseline_total+weight == price.request_total+2*lost
            checks["accepted"] += 1
            checks["free"] += 0 in price.weights.values()
            checks["positive loss"] += lost > 0
        elif optimum is None:
            checks["infeasible"] += 1
        else:
            checks["outside marked class"] += 1
    return dict(checks)


def signed_clique(t, *, quartet=False):
    if t < 7 or t % 2 == 0:
        raise ValueError("the odd order must be at least seven")
    edges = {e: i for i,e in enumerate(combinations(range(t), 2), 1)}
    active = {edges[0,j] for j in range(1, max(2, t//4)+1)}
    triples = [tuple(edges[e] for e in combinations(tri, 2)) for tri in combinations(range(t), 3)]
    selected = {}
    network = nx.DiGraph()
    for i, row in enumerate(triples):
        candidates = sorted(active.intersection(row))
        if candidates:
            selected[i] = candidates[i % len(candidates)]
        else:
            network.add_edge("start", ("row",i), capacity=1)
            for v in row:
                network.add_edge(("row",i), v, capacity=1)
                network.add_edge(v, "end", capacity=(t-3)//2)
    value, flow = nx.maximum_flow(network, "start", "end")
    assert value+len(selected) == len(triples)
    for i, row in enumerate(triples):
        if i not in selected:
            selected[i], = (v for v in row if flow["row",i][v])
    requests = [tuple(-v if v == selected[j] else v for v in row) for j,row in enumerate(triples)]
    if quartet:
        a,b,c = requests[0]
        requests.extend(((a,b,c), (-a,-b,c), (-a,b,-c), (a,-b,-c)))
    return requests, active


def clique_case(t, *, quartet=False, native=False):
    requests, active = signed_clique(t, quartet=quartet)
    price = signed_odd_price(requests, [1]*len(requests))
    assert {v for v,b in price.baseline.items() if b} == active and all(price.weights.values())
    assert price.syndrome and price.syndrome not in price.columns.values()
    assert all(col.bit_count() > 0 for col in price.columns.values())
    unmarked, rank = standard_columns(list(price.columns.values()))
    assert graphic_edges(unmarked, rank) is None
    dual = dual_columns(list(price.columns.values())+[price.syndrome])
    marked_edges = graphic_edges(dual, max(dual).bit_length())
    assert marked_edges and marked_edges[-1][0] != marked_edges[-1][1]
    assignment, delta, weight = marked_cographic_word(price)
    assert delta == int(quartet)
    assert sum(assignment[v] != price.baseline[v] for v in assignment) >= len(active)
    tables, _ = mandatory_requests(requests)
    received, _ = switched(tables, 388862+t)
    work = table_rows(received)
    word, missed, diagnostic = cographic_nomination_word(signed_tables(work), rows=work)
    assert loss(work, word) == missed == delta
    saved = None
    if native:
        saved = marked_native_scores(work, missed, 987122 if quartet else 987198, 48868, cographic=True)
    return (t, len(requests), len(active), price.baseline_total, weight, len(work), diagnostic, delta), saved


def marked_native_scores(work, expected, ring_seed, draw_seed, **method):
    raw, _ = disguise(encode(split_work(work)).rows, ring_seed)
    counts = Counter(raw)
    _, (pair, labels, switches, d), _ = acquire_regional_horn_heads(counts, **method)
    disagreement, bits = check_choices(raw, pair, switches, labels)
    assert len(disagreement) == d == expected
    if d:
        totals, _, incident = read_scopes(counts)
        bits = {}
        for v, near in incident.items():
            high, = (s for s in near if totals[s] == 3)
            bits[v] = labels[high] >> high.index(v) & 1
        choices = {tuple(v-1 for v in s): h for s,h in labels.items()}
        saved = physical(scopes(raw), [choices]*2, 16, 896, 2, target=min(disagreement)-1,
                         score=record_named_words)[-1]
    else:
        saved = native_from_selected(raw, labels, switches, score=record_named_words,
                                     draw_seed=draw_seed)[-1]
    saved["signed_ring"] = record_signed_word(raw, bits, d)
    return saved


def contracted_fano_blocks(copies):
    requests, _ = signed_clique(7)
    start = max(abs(v) for row in requests for v in row)
    audits = []
    for block in range(copies):
        names = list(range(start+10*block+1, start+10*block+11))
        a, e, h, g = names[:3], names[3:6], names[6:9], names[9]
        local = [(a[i], e[i-1], -h[i]) for i in range(3)]+[(h[i], -e[i], g) for i in range(3)]
        price = signed_odd_price(local, [1]*6)
        assert {v for v in names if not price.weights[v]} == set(h+e)
        cols = [price.columns[v] for v in h+e+a+[g]]
        standard, _ = standard_columns(cols)
        assert {c >> 3 for c in standard[3:]} == set(range(1,8))
        assert {col >> 5 for col in standard[6:]} == {1}
        audits.append(len(local))
        requests.extend(local)
    full = signed_odd_price(requests, [1]*len(requests))
    solved = marked_cographic_word(full)
    assert solved and solved[1:] == (0, 8)
    tables, _ = mandatory_requests(requests)
    received, _ = switched(tables, 398+copies)
    work = table_rows(received)
    word, missed, stats = cographic_nomination_word(signed_tables(work), rows=work)
    assert missed == loss(work, word) == 0
    return len(audits), sum(w == 0 for w in full.weights.values()), len(work), stats


if __name__ == "__main__":
    print("All odd words and attained signed cut minima", exact_costs())
    archive = json.loads(Path(__file__).with_name("marked_cographic_horn_native_words.json").read_text())
    for tag, opposed in (("clique", False), ("quartet", True)):
        stats, got = clique_case(7, quartet=opposed, native=True)
        assert archive[tag] == got
        print("Signed words and native literal scores", tag, stats,
              [(v["clauses"], v["unsatisfied"]) for v in got.values()])
    for size in (9, 15, 23):
        print("Growing nonplanar signed cliques", clique_case(size)[0])
    for copies in (1, 16):
        print("Nonregular orientation submatrices removed at zero signed price", contracted_fano_blocks(copies))
