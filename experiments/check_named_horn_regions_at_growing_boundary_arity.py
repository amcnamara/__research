"""Test signed region recognition, its higher-order controls and complete named SAT outputs."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

import networkx as nx

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices, native_from_selected
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from fork_trees_for_signed_horn_matching_regions import Circuit, FORK, boundary_ball_chain
from horn_private_agreement import horn_phases
from one_positive_seed_in_the_signed_sat_ring import acquire_regional_horn_heads, split_work
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import is_exchange
from projecting_signed_horn_regions_to_matching_constraints import HornRegion, binary_cliques, one_ball, prime_rows, regional_edge_word
from ternary_edge_factors_from_signed_sat_clauses import cube_frame, signed_tables


def all_gauges():
    count = supported = excluded = higher = 0
    for mask in range(1, 256):
        allowed = [x for x in range(8) if mask >> x & 1]
        phases = set(horn_phases(prime_rows(mask), 3))
        for g in range(8):
            assert (g in phases) == all(((x ^ g) & (y ^ g) ^ g) in allowed for x, y in product(allowed, repeat=2))
            count += 1
        try:
            region = HornRegion({(4, 9, 13): mask})
        except ValueError:
            assert not phases
            continue
        assert phases
        supported += 1
        if not is_exchange(mask):
            excluded += 1
            higher += not region.binary
        for x in range(8):
            assert (region.bits({v: x >> i & 1 for i, v in enumerate(region.sites)}) is not None) == (x in allowed)
    return count, supported, excluded, higher


class SmallBoundary:
    def __init__(self, mask, arity):
        self.mask = mask
        self.arity = arity

    def bits(self, fixed):
        yes = sum(bit << j for j, bit in fixed.items())
        positions = sum(1 << j for j in fixed)
        return next((x for x in range(1 << self.arity) if self.mask >> x & 1 and x & positions == yes), None)


def projected_shapes():
    arity = 4
    axes = range(arity)
    balls = {sum(1 << x for x in range(1 << arity) if (x ^ g).bit_count() <= 1): g for g in range(1 << arity)}
    recognized = 0
    for mask in range(1, 1 << (1 << arity)):
        model = SmallBoundary(mask, arity)
        word = model.bits({})
        sample = {v: word >> v & 1 for v in axes}
        try:
            center, = one_ball(model, axes, sample)
        except ValueError:
            assert mask not in balls
            continue
        assert sum(bit << v for v, bit in center.items()) == balls[mask]
        recognized += 1
    cliques = 0
    edges = list(combinations(axes, 2))
    for code in range(1 << len(edges)):
        graph = nx.Graph()
        graph.add_nodes_from(axes)
        graph.add_edges_from(pair for j, pair in enumerate(edges) if code >> j & 1)
        cluster = all(all(graph.has_edge(a, b) for a, b in combinations(group, 2)) for group in nx.connected_components(graph))
        for g in range(1 << arity):
            legal = [x for x in range(1 << arity) if all(not (((x ^ g) >> a) & ((x ^ g) >> b) & 1) for a, b in graph.edges)]
            try:
                classes = binary_cliques(SmallBoundary(sum(1 << x for x in legal), arity), axes)
            except ValueError:
                assert not cluster
                continue
            assert cluster and legal == [x for x in range(1 << arity)
                if all(sum((x >> v & 1) ^ bit for v, bit in c.items()) <= 1 for c in classes)]
            cliques += 1
    return 65535, recognized, 1024, cliques


def switched(tables, seed):
    rng = Random(seed)
    flips = {v: rng.randrange(2) for v in sorted({v for s in tables for v in s})}
    return {s: cube_frame(mask, sum(flips[v] << j for j, v in enumerate(s))) for s, mask in tables.items()}, flips


def matching_on_identical_ports():
    circuit = Circuit()
    a, b, c, ab, ac, bc = (circuit.fresh() for _ in range(6))
    circuit.put((a, ab, ac), FORK)
    circuit.put((b, -ab, bc), FORK)
    circuit.put((c, -ac, -bc), FORK)
    tested = 0
    for mask in range(1, 256):
        if not is_exchange(mask):
            continue
        for shift in (0, 3, 7):
            tables = circuit.tables | {(a, b, c): cube_frame(mask, shift)}
            out = regional_edge_word(tables)
            valid = any(cube_frame(mask, shift) >> x & 1 for x in (0, 1, 2, 4))
            assert (out is not None) == valid
            if out is not None:
                assert not loss(table_rows(tables), out)
            tested += 1
    return tested


def check_minor(tables, size):
    bad = {s for s, mask in tables.items() if not is_exchange(mask)}
    # Each root tree was printed in one consecutive block of size b-2, in postorder.
    forest = [s for s in tables if s in bad]
    blocks = [forest[i:i+size-2] for i in range(0, len(forest), size-2)]
    assert len(blocks) == size
    hulls = []
    for tree in blocks:
        g = nx.Graph()
        g.add_nodes_from(tree)
        g.add_edges_from((a, b) for a, b in combinations(tree, 2) if set(a).intersection(b))
        assert nx.is_tree(g)
        hulls.append({v for s in tree for v in s})
    assert all(len(a & b) == 1 for a, b in combinations(hulls, 2))
    return len(bad), sum(len(a & b) for a, b in combinations(hulls, 2))


def signed_chain(size, *, named=False, printed=True):
    positive, roots, chosen = boundary_ball_chain(size)
    negative, _, _ = boundary_ball_chain(size, opposed=True)
    bad, minor_edges = check_minor(positive, size)
    positive, frame = switched(positive, 64193+size)
    negative, _ = switched(negative, 64193+size)
    work, opposed = map(table_rows, (positive, negative))
    assert [tuple(map(abs, row)) for row in work] == [tuple(map(abs, row)) for row in opposed]
    solution = regional_edge_word(signed_tables(work))
    assert [j for j, v in enumerate(roots) if solution[v] ^ frame[v]] == [chosen]
    assert not loss(work, solution) and regional_edge_word(signed_tables(opposed)) is None
    saved = None
    if printed:
        raw, _ = disguise(encode(split_work(work)).rows, 435331+size)
        raw_no, _ = disguise(encode(split_work(opposed)).rows, 435331+size)
        assert [tuple(map(abs, row)) for row in raw] == [tuple(map(abs, row)) for row in raw_no]
        _, (pair, labels, switches, cost), _ = acquire_regional_horn_heads(Counter(raw))
        difference, bits = check_choices(raw, pair, switches, labels)
        assert not difference and not cost and not loss(raw, bits)
        assert acquire_regional_horn_heads(Counter(raw_no)) is None
        if named:
            saved = native_from_selected(raw, labels, switches, score=record_named_words, draw_seed=117215)[-1]
            saved["signed_ring"] = record_signed_word(raw, bits)
    return (size, len(work), bad, minor_edges, chosen, 200*len(work)), saved


if __name__ == "__main__":
    print("All semantic gauges and genuinely ternary exceptional gates", all_gauges())
    print("All four-axis projected relations and signed pair-graph controls", projected_shapes())
    print("Independent small matching and exchange constraints on identical terminal sets", matching_on_identical_ports())
    short, saved = signed_chain(5, named=True)
    assert saved == json.loads(Path(__file__).with_name("regional_horn_head_native_words.json").read_text())
    print("Five-port signed raw and native words", short, [(k, v["clauses"], v["unsatisfied"]) for k, v in saved.items()])
    print("Growing signed interfaces, clique-minor edges and unique recovered port",
          signed_chain(11)[0], signed_chain(32, printed=False)[0])
