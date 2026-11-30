"""Measure the two conditional costs on actual small limbs and join many such edges."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
from random import Random

import networkx as nx

from a_received_common_orientation_for_signed_nomination_costs import common_orientation_word, select_split
from check_connected_regular_horn_heads_with_r10_minors import R10, limb_requests
from check_marked_cographic_prices_and_both_horn_head_words import marked_native_scores
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from graphic_row_syndromes_on_signed_pivot_clauses import minimum_join
from marked_cographic_syndromes_on_antipodal_horn_regions import priced_nomination_word, signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns
from signed_regular_circuits_for_antipodal_horn_words import marked_regular_word
from ternary_edge_factors_from_signed_sat_clauses import signed_tables
from weighted_joins_at_shared_signed_horn_orientations import block_nomination_word, block_price_word


def local_tariffs():
    table = {}
    for t in (3, R10[5]):
        rows, _, blocks = limb_requests([t])
        names, _ = blocks[0]
        best = [None, None]
        for bits in product(range(2), repeat=10):
            word = dict(zip(names, bits))
            for a,b,h in rows[::2]:
                word[h] = 1 ^ word[abs(a)] ^ (a < 0) ^ word[abs(b)] ^ (b < 0)
            counts = [sum(word[abs(v)] ^ (v < 0) for v in row) for row in rows]
            if all(k % 2 for k in counts):
                delta = counts.count(3)
                k = word[1]
                best[k] = delta if best[k] is None else min(best[k],delta)
        table[t] = best
    assert table == {3:[0,1], R10[5]:[0,0]}
    return table


def central_source(graph, tariffs):
    edges = {tuple(sorted(e)): i for i,e in enumerate(sorted(tuple(sorted(e)) for e in graph.edges), 1)}
    top = len(edges)
    requests = []
    for v in sorted(graph):
        row = [edges[tuple(sorted((u,v)))] for u in sorted(graph[v])]
        if len(row) == 3:
            requests.append(tuple(row))
        else:
            assert len(row) == 4
            top += 1
            a,b,c,d = row
            requests.extend(((a,b,top),(-top,c,d)))
    for (a,b), shared in edges.items():
        target, preferred = tariffs[a,b]
        rows, _, _ = limb_requests([target])
        rename = {1: -shared if preferred else shared}
        for v in sorted({abs(v) for row in rows for v in row}-{1}):
            top += 1
            rename[v] = top
        requests.extend(tuple(rename[abs(v)] if v > 0 else -rename[-v] for v in row) for row in rows)
    return requests, edges


def central_instance(side, mode):
    graph = nx.complete_graph(4) if side == 0 else nx.grid_2d_graph(side,side,periodic=True)
    tariffs = {}
    matching = set()
    for e in graph.edges:
        a,b = sorted(e)
        tile = (a,b) not in ((0,2),(1,3)) if side == 0 else (a[0]//2,a[1]//2) == (b[0]//2,b[1]//2)
        paired = (a,b) in ((0,1),(2,3)) if side == 0 else a[0] == b[0] and a[1] % 2 == 0 and b[1] == a[1]+1
        if paired:
            matching.add((a,b))
        tariffs[a,b] = (R10[5] if mode == "tiles" and tile else 3, int(mode == "defect" and paired))
    if mode == "defect":
        tariffs[min(matching)] = (3,0)
    requests, edges = central_source(graph, tariffs)
    price = signed_odd_price(requests, [1]*len(requests))
    return graph, requests, edges, price


def compare_core(side, mode, *, native=False):
    graph, requests, edges, price = central_instance(side, mode)
    free = [v for v,w in price.weights.items() if not w]
    paid = [v for v,w in price.weights.items() if w]
    std, _ = standard_columns([price.columns[v] for v in free+paid]+[price.syndrome])
    shift = max(std[:len(free)]).bit_length()
    cols = [c >> shift for c in std[len(free):]]
    split = select_split(cols)
    assert split.width_bound >= 5*(len(edges)-1)-len(graph)+1
    assert common_orientation_word(price) is None and marked_regular_word(price) is None
    used = Counter()
    def record(kind, m, r):
        used[kind,m,r] += 1
    word, lost, paid_price = block_price_word(price, record=record)
    wanted = {"tiles":0, "defect":1, "dark":len(graph)//2}[mode]
    assert lost == wanted
    selected = {edge for edge,v in edges.items() if word[v]}
    if mode == "tiles" or mode == "dark":
        assert len(selected) == len(graph)//2 and len({v for edge in selected for v in edge}) == len(graph)
    assert sum(sum(word[abs(v)] ^ (v < 0) for v in row) != 1 for row in requests) == wanted
    assert any(kind == "join" and m == len(edges)-(len(graph)//2-1 if mode == "defect" else 0)
               for kind,m,_ in used)
    tables, _ = mandatory_requests(requests)
    received, _ = switched(tables, 4919+side)
    work = table_rows(received)
    native_bits, actual, _ = block_nomination_word(signed_tables(work), rows=work)
    assert loss(work, native_bits) == actual == wanted
    saved = None
    if native:
        for earlier in (common_orientation_word, marked_regular_word):
            assert priced_nomination_word(signed_tables(work), work, earlier) is None
        raw_seed = 881632 if mode == "defect" else 881643
        saved = marked_native_scores(work, actual, raw_seed, 49887, blocks=True)
    return (len(graph), len(edges), len(requests), split.width_bound, paid_price, wanted, len(work), dict(used)), saved


def random_weights():
    rng = Random(395523)
    accepted = atoms = 0
    for _ in range(125):
        n = rng.randint(2,7)
        rows = [tuple(rng.choice((1,-1))*rng.randint(1,n) for _ in range(3)) for _ in range(rng.randint(1,13))]
        weights = [rng.randint(1,5) for _ in rows]
        price = signed_odd_price(rows,weights)
        got = block_price_word(price,width=10)
        opt = None
        for bits in product(range(2), repeat=n):
            counts = [sum(bits[abs(v)-1] ^ (v < 0) for v in row) for row in rows]
            if all(k % 2 for k in counts):
                cost = sum(w for k,w in zip(counts,weights) if k == 3)
                opt = cost if opt is None else min(opt, cost)
                atoms += 1
        assert (got is None) == (opt is None)
        if got:
            assert got[1] == opt
            accepted += 1
    return accepted, atoms


def weighted_parallel_edges():
    edges = [(0,1),(0,1),(1,2),(0,2),(2,2),(3,4),(3,4)]
    checked = 0
    for weights in ((9,2,3,10,0,5,1), (0,8,1,0,4,0,3), (3,3,2,1,7,4,4)):
        best = {}
        for mask in range(1 << len(edges)):
            boundary = 0
            for i,(u,v) in enumerate(edges):
                if mask >> i & 1:
                    boundary ^= (1 << u) ^ (1 << v)
            cost = sum(w for i,w in enumerate(weights) if mask >> i & 1)
            best[boundary] = min(best.get(boundary, cost), cost)
        for mask in range(1 << len(edges)):
            bits = [mask >> i & 1 for i in range(len(edges))]
            selected = minimum_join(edges, bits, weights)
            have = want = 0
            for i,(u,v) in enumerate(edges):
                boundary = (1 << u) ^ (1 << v)
                if i in selected:
                    have ^= boundary
                if bits[i]:
                    want ^= boundary
            assert have == want and sum(weights[i] for i in selected) == best[want]
            checked += 1
    return checked


if __name__ == "__main__":
    print("All odd local orientations and the two actual terminal prices", local_tariffs())
    print("Weighted graph and non-graphic block controls", random_weights())
    print("Weighted joins on parallel, zero-cost and disconnected labelled edges", weighted_parallel_edges())
    archive = json.loads(Path(__file__).with_name("weighted_join_horn_native_words.json").read_text())
    for mode in ("tiles","defect"):
        stats, got = compare_core(0,mode,native=True)
        assert got == archive[mode]
        print("Graph core with several signed contacts and true named outputs", mode,stats,
              [(x["clauses"],x["unsatisfied"]) for x in got.values()])
    for side,mode in ((4,"tiles"),(4,"dark"),(6,"tiles")):
        print("Square torus, acquired paid graph and whole conditional loss", side,mode,compare_core(side,mode)[0])
