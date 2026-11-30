"""Replay exact signed region projections, weighted exchanges, and named raw and native words."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices, native_from_selected
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from clause_transversals_from_signed_horn_region_queries import NominationRegions, maximum_transversal
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from independent_separating_parities_for_two_scope_sat import read_scopes
from monotone_predicates_in_two_use_signed_horn_regions import Monotone, cycle_predicate, print_predicate, uniform_or_broken
from one_positive_seed_in_the_signed_sat_ring import acquire_regional_horn_heads, read_ring, read_split, split_work
from projecting_signed_horn_regions_to_matching_constraints import regional_edge_word
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def binary_rank(columns):
    pivots = {}
    for v in columns:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def weighted_exchanges():
    rng = Random(37266)
    colors = [(1, 2, 3), (4, 5, 6), (7, 8, 9), (10, 11, 12)]
    exchanges = 0
    for k in range(256):
        columns = [rng.randrange(1 << (1+k % 6)) for _ in range(12)]
        rank = lambda names: binary_rank(columns[v-1] for v in names)
        independent = lambda names: rank(names) == len(names)
        weights = [rng.randrange(1, 20) for _ in colors]
        selected, paths = maximum_transversal(colors, independent, weights)
        choices = product(*[(0, *row) for row in colors])
        exact = max(sum(w for v, w in zip(word, weights) if v) for word in choices
                    if independent([v for v in word if v]))
        assert sum(weights[i] for i in selected) == exact
        deficiency = max(len(j)-rank(v for i in j for v in colors[i])
                         for q in range(5) for j in combinations(range(4), q))
        assert 4-len(selected) == deficiency
        exchanges += sum(len(p) > 1 for p in paths)
    assert exchanges > 0
    return 256, 256*4**4, 256*16, exchanges


def is_forest(edges, selected):
    parent = {v: v for edge in edges for v in edge}

    def find(v):
        while v != parent[v]:
            v = parent[v]
        return v

    for v in selected:
        a, b = map(find, edges[v-1])
        if a == b:
            return False
        parent[a] = b
    return True


def graphic_control(deficient):
    edges = [(0, 1)]*3+[(0, 2), (0, 2) if deficient else (2, 3), (0, 2)]+[(1, 2)]*3
    colors = [(1, 2, 3), (4, 5, 6), (7, 8, 9)]
    logic, forbid = cycle_predicate(edges)
    tables, _ = print_predicate(logic, forbid, colors)
    tables, frame = switched(tables, 62367)
    work = table_rows(tables)
    system = NominationRegions(signed_tables(work))
    for x in range(512):
        chosen = {v for v in range(1, 10) if x >> (v-1) & 1}
        assert system.independent(chosen) == is_forest(edges, chosen)
    try:
        regional_edge_word(signed_tables(work))
    except ValueError:
        pass
    else:
        raise AssertionError("the boundary contains a three-element circuit with feasible pairs")
    if deficient:
        prices = (7, 11, 3)
        repeated = list(work)
        for group, price in zip(colors, prices):
            repeated += [tuple(-v if frame[v] else v for v in group)]*(price-1)
        own, cost, _, _ = NominationRegions(signed_tables(work), rows=repeated).fit()
        assert loss(repeated, own) == cost == min(prices)
    parent = split_work(work)
    received, _ = disguise(encode(parent).rows, 18674 if deficient else 18676)
    counts = Counter(received)
    restored, _, _ = read_split(read_ring(counts).old)
    normalized = NominationRegions(signed_tables(restored), rows=restored)
    _, missing, paths, queries = normalized.fit()
    heads, (pair, labels, switches, d), mode = acquire_regional_horn_heads(counts, matroid=True)
    assert mode == "decoded direct matroid nominations" and len(heads) == len(parent)
    disagreements, bits = check_choices(received, pair, switches, labels)
    assert d == len(disagreements) == missing == int(deficient)
    if not deficient:
        assert max(map(len, paths)) >= 2
        saved = native_from_selected(received, labels, switches, score=record_named_words, draw_seed=72331)[-1]
    else:
        total, _, incident = read_scopes(counts)
        bits = {}
        for v, adjacent in incident.items():
            high, = (s for s in adjacent if total[s] == 3)
            bits[v] = labels[high] >> high.index(v) & 1
        choices = {tuple(v-1 for v in s): h for s, h in labels.items()}
        saved = physical(scopes(received), [choices]*2, 16, 896, 2, target=min(disagreements)-1,
                         score=record_named_words)[-1]
    assert [saved[k]["unsatisfied"] for k in ("bare", "decorated")] == [16*int(deficient)]*2
    saved["signed_ring"] = record_signed_word(received, bits, d)
    return (len(work), len(received), queries, paths, missing), saved


def growing_graphic(side):
    size = side*side+1
    edges = [(v, (v+step) % size) for v in range(1, size) for step in (1, side, side+1)]
    colors = [tuple(range(i, i+3)) for i in range(1, len(edges)+1, 3)]
    logic, forbid = cycle_predicate(edges)
    tables, _ = print_predicate(logic, forbid, colors)
    tables, frame = switched(tables, 26823+side)
    work = table_rows(tables)
    system = NominationRegions(signed_tables(work))
    word, missing, paths, queries = system.fit()
    chosen = [v for v in range(1, len(edges)+1) if word[v] != frame[v]]
    assert not loss(work, word) and not missing and len(chosen) == size-1 and is_forest(edges, chosen)
    return size, len(edges), len(tables), len(work), len(paths), queries


def truncated_fano(triples):
    blocks = 3*triples
    logic = Monotone(7*blocks)
    colors = [(21*k+a, 21*k+a+7, 21*k+a+14) for k in range(triples) for a in range(1, 8)]
    circuits = []
    for size in range(3, 5):
        for s in combinations(range(1, 8), size):
            if binary_rank(s) < size and all(binary_rank(s[:j]+s[j+1:]) == size-1 for j in range(size)):
                circuits.append(s)
    assert len(circuits) == 14
    bad = [logic.fold("and", (7*k+i for i in s)) for k in range(blocks) for s in circuits]
    bad.append(logic.at_least(range(1, logic.inputs+1), len(colors)+1))
    tables, _ = print_predicate(logic, logic.fold("or", bad), colors)
    tables, frame = switched(tables, 88925+triples)
    work = table_rows(tables)
    system = NominationRegions(signed_tables(work))
    for x in range(128):
        s = {i for i in range(1, 8) if x >> (i-1) & 1}
        assert system.independent(s) == (binary_rank(s) == len(s))
    beyond = {7*k+i for k in range(blocks) for i in (1, 2, 4)}
    sample = sorted(beyond)[:len(colors)+1]
    assert not system.independent(sample) and all(system.independent(set(sample)-{v}) for v in sample)
    word, missing, _, queries = system.fit()
    assert not missing and not loss(work, word)
    selected = {v for c in colors for v in c if word[v] != frame[v]}
    assert len(selected) == len(colors)
    assert all(binary_rank(v-7*k for v in selected if 7*k < v <= 7*k+7)
               == sum(7*k < v <= 7*k+7 for v in selected) for k in range(blocks))
    return blocks, len(colors), len(tables), len(work), queries


def recognition_controls():
    rows = [tuple((1 if k >> (i-1) & 1 else -1)*i for i in range(1, 4)) for k in range(8)]
    words = [frozenset(i for i in range(1, 9) if x >> (i-1) & 1) for x in range(256)]
    patterns = [0, 1, 3, 15, 51, 85, 129, 215, 255]+[255^(1 << k) for k in range(8)]
    removed = tests = witnesses = 0
    for index in patterns:
        formula = [r for j, r in enumerate(rows) if index >> j & 1]
        logic, forbid = uniform_or_broken(formula, 3)
        tables, _ = print_predicate(logic, forbid, [(v,) for v in range(1, 9)])
        tables, _ = switched(tables, index+26822)
        work = table_rows(tables)
        system = NominationRegions(signed_tables(work))
        assert len(system.regions) == 1 and len(system.regions[0][0]) == 8
        deleted = set()
        for x in range(8):
            bits = {i: x >> (i-1) & 1 for i in range(1, 4)}
            if loss(formula, bits):
                continue
            s = frozenset(2*i-1+bits[i] for i in bits)
            deleted.update((s|{7}, s|{8}))
            larger = (s-{min(s)})|{7, 8}
            assert system.independent(s) and system.independent(larger)
            assert all(not system.independent(s|{v}) for v in larger-s)
            witnesses += 1
        for s in words:
            assert system.independent(s) == (len(s) <= 4 and s not in deleted)
            tests += 1
        removed += len(deleted)
        word, missing, _, _ = system.fit()
        assert not missing and not loss(work, word)
        # A common dummy witness for both answers to the recognition problem.
        dummy = {next(v for v in c if v > 8) for c in system.colors}
        ports, region = system.regions[0]
        shared = system.pins(system.center, dummy)
        inside = region.solve(system.pins(ports, dummy))
        assert inside is not None and not loss(work, shared|inside)
    return len(patterns), tests, removed, witnesses


if __name__ == "__main__":
    print("Weighted graphic and binary exchanges, brute transversals, rank deficits and nontrivial paths",
          weighted_exchanges())
    archive = json.loads(Path(__file__).with_name("matroid_horn_nomination_native_words.json").read_text())
    for key, deficient in (("tree", False), ("deficient", True)):
        details, saved = graphic_control(deficient)
        assert archive[key] == saved
        print("Scrambled signed graphic port queries, path and literal scores", key, details,
              [(v["clauses"], v["unsatisfied"]) for v in saved.values()])
    print("Growing signed graphic rank", growing_graphic(4))
    print("Connected truncated Fano sums", [truncated_fano(k) for k in (1, 2)])
    print("Two removed bases per witness on explicit Horn circuits and full free-nomination witnesses",
          recognition_controls())
