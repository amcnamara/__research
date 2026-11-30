"""Check the recovered boundary shapes, their query costs and the original literal words."""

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
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from independent_separating_parities_for_two_scope_sat import read_scopes
from joint_projection_clause_forest import binary_word
from monotone_predicates_in_two_use_signed_horn_regions import Monotone, print_predicate
from nonlinear_two_mode_gates_on_signed_clause_nominations import forced_port_clique, guarded_complete_pairs, nonlinear_nominations
from one_positive_seed_in_the_signed_sat_ring import acquire_regional_horn_heads, split_work
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import is_exchange
from recovering_two_nomination_modes_from_signed_horn_pins import (
    orientation_clauses, recovered_boxes, tolerant_mode_chart, two_boxes, two_mode_word,
)
from ternary_edge_factors_from_signed_sat_clauses import cube_frame, signed_tables


def finite_shapes(n, gauges):
    axes = tuple(range(n))
    words = [frozenset(v for v in axes if x >> v & 1) for x in range(1 << n)]
    supports = {(high, low): sum(1 << j for j, w in enumerate(words) if high <= w and not low & w)
                for high in words for low in words if not high & low}
    one = set(supports.values())
    two = {a | b for a, b in product(one, repeat=2)}
    identities = admitted = changed = 0
    for relation in range(1, 1 << (1 << n)):
        allowed = [x for x in range(1 << n) if relation >> x & 1]
        if any(not (relation >> (x & y) & 1) for x, y in combinations(allowed, 2)):
            continue
        for gauge in gauges:
            actual = sum(1 << (x ^ gauge) for x in allowed)
            models = lambda high, low: bool(actual & supports[high, low])
            try:
                boxes = two_boxes(axes, words[((1 << n)-1) ^ gauge], models)
            except ValueError:
                assert actual not in two
            else:
                covered = 0
                for box in boxes:
                    covered |= supports[box]
                assert covered == actual and len(boxes) == (1 if actual in one else 2)
                admitted += 1
                changed += any(high for high, _ in boxes)
            identities += 1
    return identities, admitted, changed


def close_misses(n):
    axes = tuple(range(1, n+1))
    first, second = [frozenset(part) for part in (axes[:n//2], axes[n//2:])]
    cross = list(product(first, second))
    total = 0
    for shape in product((0, 1, 2), repeat=n):
        yes = {v for v, bit in zip(axes, shape) if bit == 1}
        no = {v for v, bit in zip(axes, shape) if bit == 2}
        uniform = yes <= first or yes <= second
        different = [pair for pair in cross if not uniform and yes <= set(pair) and not no.intersection(pair)]
        assert len(different) <= 1
        total += bool(different)
    assert total >= len(cross)
    # The second family erases one interior word while keeping a single global maximal nomination.
    missed = {v for v in axes if v % 2}
    logic = Monotone(n)
    tables, _ = print_predicate(logic, logic.fold("and", axes), [(v,) for v in axes])
    adjusted = {s: m if is_exchange(m) else cube_frame(m, sum((v <= n and v not in missed) << j
                for j, v in enumerate(s))) for s, m in tables.items()}
    received, _ = switched(adjusted, 70327)
    sys = NominationRegions(signed_tables(table_rows(received)))
    assert all(sys.independent({v for v in axes if x >> (v-1) & 1}) == (x != sum(1 << (v-1) for v in missed))
               for x in range(1 << n))
    try:
        recovered_boxes(sys)
    except ValueError:
        pass
    else:
        raise AssertionError("a missing interior truth word was accepted as two boxes")
    return len(cross), 3**n, total, 1 << n


def weighted_mixed_charts():
    rng = Random(1688)
    sites = range(1, 5)
    possible = [tuple(a*s for a, s in zip(scope, signs)) for width in range(1, 4)
                for scope in combinations(sites, width) for signs in product((1, -1), repeat=width)]
    for _ in range(128):
        rows = rng.sample(possible, rng.randrange(2, 12))
        costs = [rng.randrange(1, 8) for _ in rows]
        def score(chart):
            return sum(w for row, w in zip(rows, costs) if sum(chart[abs(l)] if l > 0 else 2-chart[abs(l)]
                                                              for l in row) > 2)
        chart, result = tolerant_mode_chart(rows, costs)
        exact = min(score(dict(zip(sites, x))) for x in product(range(3), repeat=4))
        assert score(chart) == result and exact <= result <= 6*exact
    return 128, 128*81


def forced_cliques():
    rng = Random(9894)
    result = []
    for size in (4, 9, 23):
        hidden = tuple(rng.randrange(2) for _ in range(size))
        tables, groups = forced_port_clique(hidden)
        received, frame = switched(tables, 3759+size)
        work = table_rows(received)
        word, lost, diagnostics = two_mode_word(signed_tables(work), rows=work)
        assert not lost and not loss(work, word) and not diagnostics[3]
        for bit, places in zip(hidden, groups):
            assert {word[abs(v)] ^ frame[abs(v)] ^ (v < 0) for v in places} == {bit}
        opposed, _ = forced_port_clique(hidden, opposed=True)
        opposed, _ = switched(opposed, 3759+size)
        wrong = table_rows(opposed)
        assert two_mode_word(signed_tables(wrong), rows=wrong) is None
        result.append((size, len(work), diagnostics[-1]))
    return result


def large_quotient(size, *, opposed=False, output=False):
    original = guarded_complete_pairs(size, opposed=opposed)
    tables, _ = nonlinear_nominations(original)
    received, _ = switched(tables, 94701+size)
    work = table_rows(received)
    system = NominationRegions(signed_tables(work))
    boxes, calls = recovered_boxes(system)
    assert len(boxes) == 2*size and all(len(faces) == 2 for faces in boxes)
    assert all(not high for faces in boxes for high, _ in faces)
    _, _, clauses, _, fixed = orientation_clauses(system, boxes, lambda *args: 1)
    assert not fixed and all(len(row) == 3 for row in clauses)
    assert binary_word(2*size, [pair for c in clauses for pair in combinations(c, 2)]) is None
    word, missed, diagnostic = two_mode_word(system.tables, rows=work)
    assert loss(work, word) == missed == int(opposed) and diagnostic[3] == int(opposed)
    assert len(clauses) == len(original) == 4*size*(size-1)+size
    # Within each region all singletons are indispensable, and one pair of opposite shores conflicts.
    for faces, (ports, _) in zip(boxes, system.regions):
        p, q = [set(ports)-set(low) for _, low in faces]
        assert p and q and not p & q and p|q == set(ports)
    audit = (size, len(clauses), len(system.colors)-len(boxes), max(len(p) for p, _ in system.regions),
             len(tables), len(work), calls, missed)
    saved = None
    if output:
        parent = split_work(work)
        raw, _ = disguise(encode(parent).rows, 262637 if opposed else 262629)
        counts = Counter(raw)
        _, (pair, labels, switches, d), _ = acquire_regional_horn_heads(counts, modes=True)
        disagreement, bits = check_choices(raw, pair, switches, labels)
        assert len(disagreement) == d == missed
        if d:
            totals, _, incident = read_scopes(counts)
            bits = {}
            for v, near in incident.items():
                high, = (s for s in near if totals[s] == 3)
                bits[v] = labels[high] >> high.index(v) & 1
            choices = {tuple(v-1 for v in s): h for s, h in labels.items()}
            saved = physical(scopes(raw), [choices]*2, 16, 896, 2, target=min(disagreement)-1,
                             score=record_named_words)[-1]
        else:
            saved = native_from_selected(raw, labels, switches, score=record_named_words, draw_seed=218340)[-1]
        saved["signed_ring"] = record_signed_word(raw, bits, d)
    return audit, saved


if __name__ == "__main__":
    print("Exact signed Horn projections, one/two-box witnesses and fixed-positive faces",
          finite_shapes(3, range(8)), finite_shapes(4, (0, 5, 15)))
    print("Cross-shore distinctions and single missing interior word", close_misses(8))
    print("Weighted mixed-width q-Horn deletions against all charts", weighted_mixed_charts())
    print("Two compulsory port words, unique hidden orientation and one reversed edge", forced_cliques())
    archive = json.loads(Path(__file__).with_name("two_mode_nomination_native_words.json").read_text())
    for tag, opposed in (("guarded", False), ("opposed", True)):
        stats, result = large_quotient(3, opposed=opposed, output=True)
        assert archive[tag] == result
        print("Two recovered modes and actual raw/native verifier counts", tag, stats,
              [(v["clauses"], v["unsatisfied"]) for v in result.values()])
    print("Growing signed regions, compulsory matroid deficit and named work score", large_quotient(7)[0])
