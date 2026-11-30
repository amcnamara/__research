"""Check coverage, all local restrictions, and literal words on a connected mixed-table torus."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from random import Random

import networkx as nx

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise, torus_groups
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from independent_separating_parities_for_two_scope_sat import read_scopes
from one_positive_seed_in_the_signed_sat_ring import acquire_horn_heads, read_ring, read_split, split_work
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import cover_pins, is_exchange, pin_mask, sparse_edge_word
from projected_clause_labels_on_the_compact_sat_source import collision_limits, tuple_price_enclosure
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def exact_coverage():
    rng = Random(176017)
    checked = balanced = 0
    for candidate in nx.graph_atlas_g():
        if not 1 <= len(candidate) <= 6 or max(dict(candidate.degree()).values()) > 3:
            continue
        seen = {v: [] for v in candidate}
        next_pin = 1
        for a, b in candidate.edges():
            seen[a].append(next_pin)
            seen[b].append(next_pin)
            next_pin += 1
        for sites in seen.values():
            while len(sites) < 3:
                sites.append(next_pin)
                next_pin += 1
        vertices = [tuple(s) for s in seen.values()]
        nu = len(nx.max_weight_matching(candidate, maxcardinality=True))
        # The longest brute-force budget needed is three, including isolated scopes.
        for r in range(min(3, len(vertices))+1):
            masks = [set(s) for s in combinations(range(1, next_pin), r)]
            for weights in [dict.fromkeys(vertices, 1), {s: rng.randrange(1, 13) for s in vertices}]:
                chosen = cover_pins(weights, r)
                def price(pins):
                    return sum(w for s, w in weights.items() if not pins.isdisjoint(s))
                assert len(chosen) <= r and price(chosen) == max(map(price, masks))
                if set(weights.values()) == {1}:
                    assert price(chosen) == min(len(vertices), 2*r, r+nu)
                    balanced += 1
                checked += 1
    return checked, balanced


def local_pins():
    checked = 0
    for mask in range(1, 256):
        for pos in range(3):
            for b in (0, 1):
                fiber = mask & pin_mask((1, 2, 3), {pos+1: b})
                assert not fiber or is_exchange(fiber)
                checked += 1
    return checked


def mixed_torus(side, columns):
    groups = sum(torus_groups(side), [])
    tables = {}
    witness = {}
    exceptional = 0
    for i, scope in enumerate(groups):
        # Exactly one edge of each toroidal vertex has residue zero.
        chosen = next(k for k, v in enumerate(scope) if (v-1) % 3 == 0)
        target = 1 << chosen
        if i % (side*side) // side < columns:
            extra = target ^ (1 << ((chosen+1) % 3))
            mask = (1 << target) | (1 << (target ^ 7)) | (1 << extra)
            exceptional += 1
        else:
            mask = sum(1 << j for j in (1, 2, 4))
        tables[scope] = mask
        for k, v in enumerate(scope):
            assert witness.setdefault(v, int(k == chosen)) == int(k == chosen)
    work = table_rows(tables)
    assert not loss(work, witness)
    reads = signed_tables(work)
    assert sum(not is_exchange(mask) for mask in reads.values()) == exceptional
    return work, exceptional


def signed_words(side, columns, *, named=False):
    work, t = mixed_torus(side, columns)
    parent = split_work(work)
    received, _ = disguise(encode(parent).rows, 192843+side)
    counts = Counter(received)
    layer = read_ring(counts)
    restored, _, _ = read_split(layer.old)
    tables = signed_tables(restored)
    word, allowance = sparse_edge_word(restored, tables)
    assert 0 <= loss(restored, word) <= allowance <= t
    heads, (pair, labels, switched, d), mode = acquire_horn_heads(counts)
    disagreement, _ = check_choices(received, pair, switched, labels)
    assert len(heads) == len(parent) and len(disagreement) == d <= allowance
    assert d > 0 and mode == "relaxed direct edge source"
    total, _, ends = read_scopes(counts)
    raw = {}
    for v, near in ends.items():
        high, = (s for s in near if total[s] == 3)
        raw[v] = labels[high] >> high.index(v) & 1
    assert loss(received, raw) == d
    saved = None
    if named:
        chosen = {tuple(v-1 for v in s): h for s, h in labels.items()}
        result = physical(scopes(received), [chosen]*2, 16, 896, 2,
                          target=min(disagreement)-1, score=record_named_words)
        assert result[:4] == (16, 896, 240, 16)
        saved = result[-1] | {"signed_ring": record_signed_word(received, raw, d)}
        assert [saved[k]["unsatisfied"] for k in ("bare", "decorated")] == [16, 16]
    return (side, columns, len(parent), t, allowance, d, 159*len(parent)//allowance), saved


def numerical_prices():
    _, sufficient, _ = collision_limits()
    assert sufficient < Fraction(1, 600)
    # The exponential upper bound via (1-x/k)^(-k) is rational.
    x = Fraction(159*250, 25*249)
    assert (1-x/8192)**8192 > Fraction(1, 600)
    safety = Fraction(32, 1 << 25)
    values = []
    for u, m, d in ((120000, 1000000, 1425), (360000, 10000000, 4750)):
        _, hi = tuple_price_enclosure((12*m-d, 0, d), u)
        assert hi+safety < Fraction(3, 32)
        values.append((u, m, d, float(hi+safety)))
    return values


if __name__ == "__main__":
    print("Exact uniform and weighted coverage optima, all ternary pin fibers", exact_coverage(), local_pins())
    print("Certified prices of imperfect evaluations at finite repetition", numerical_prices())
    controls, cert = signed_words(4, 3, named=True)
    assert cert == json.loads(Path(__file__).with_name("sparse_horn_head_native_words.json").read_text())
    print("Complete named words", controls, [(k, v["unsatisfied"], v["clauses"]) for k, v in cert.items()])
    print("Mixed exchange and exceptional scopes on the same torus", signed_words(7, 4)[0])
