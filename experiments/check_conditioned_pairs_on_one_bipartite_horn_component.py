"""Check forbidden pairs on a matching-covered host and rescore both original printers."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

import networkx as nx

from check_cographic_unmarked_horn_gap_and_fano_target import request_losses
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_packed_two_edge_horn_words import direct_checks
from check_pair_conflict_matchings_and_the_original_horn_words import actual_pair, binary_source, opposite_optima
from check_pair_conflict_matchings_and_the_original_horn_words import check_host_path_decomposition, consistent_work_word
from check_antipodal_region_gap_on_signed_ternary_requests import read_old as read_ports
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from guarded_cubic_matching_hosts_for_positive_horn_conflicts import extend_old, guarded_host, opened_cube, read_old
from many_retained_horn_heads_on_a_direct_signed_split import lift_split_work, rounded_split_work
from marked_cographic_syndromes_on_antipodal_horn_regions import signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import split_work
from pair_projections_of_matchings_on_signed_horn_requests import matching_queries, projected_matching_word, remove_implied_conflicts
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def guard_prices():
    graph = nx.Graph()
    vertices = opened_cube(graph)
    edge_list = list(graph.edges)
    prices, perfect = {}, Counter()
    for word in product((0,1),repeat=len(edge_list)+3):
        u,v,slack = word[-3:]
        degree = Counter({vertices[0]:u,vertices[1]:v})
        for bit,(s,t) in zip(word,edge_list):
            degree[s] += bit
            degree[t] += bit
        failures = sum(degree[x] != 1 for x in vertices)
        if not failures and not slack:
            perfect[u,v] += 1
        value = failures+int(u+v+slack != 1)
        prices[u,v] = min(prices.get((u,v),10),value)
    assert prices == {(0,0):0,(0,1):1,(1,0):1,(1,1):1}
    assert set(perfect) == {(0,0),(1,1)}
    return 2**(len(edge_list)+3), dict(perfect), prices


def cut_implications():
    graphs = [nx.cubical_graph(),nx.complete_bipartite_graph(3,3),nx.circular_ladder_graph(6)]
    joined = nx.disjoint_union(graphs[0],graphs[0])
    joined.remove_edges_from(((0,1),(8,9)))
    joined.add_edges_from(((0,9),(1,8)))
    graphs.append(joined)
    reports = []
    for graph in graphs:
        assert nx.is_bipartite(graph) and nx.is_biconnected(graph)
        edges = list(graph.edges)
        for i,(a,b) in enumerate(edges,1):
            graph[a][b]["name"] = i
        oracle = matching_queries(graph)
        assert all(oracle({i:1}) is not None for i in range(1,len(edges)+1))
        cuts = tests = 0
        for i,j in combinations(range(1,len(edges)+1),2):
            opened = graph.copy()
            opened.remove_edges_from((edges[i-1],edges[j-1]))
            cut = not nx.is_connected(opened)
            for a,b in ((i,j),(j,i)):
                assert (oracle({a:1,b:0}) is None) == cut
                tests += 1
            cuts += cut
        reports.append((len(graph),tests,cuts))
    assert reports[-1][-1] and all(row[-1] == 0 for row in reports[:-1])
    return reports


def word_comparison(size, sign, *, check_predecessor):
    enc = guarded_host(binary_source(size,sign),paired_cuts=True)
    assert nx.is_biconnected(enc.graph) and nx.is_bipartite(enc.graph) and nx.check_planarity(enc.graph)[0]
    assert not list(nx.bridges(enc.graph))
    price = signed_odd_price(enc.requests,[1]*len(enc.requests))
    if check_predecessor:
        before = {}
        assert projected_matching_word(price,record=before) is None
        assert before["components"] == 1 and before["bridges"] == 0 and before["infeasible_projection"]
    after = {}
    word,_,_ = projected_matching_word(price,condition_pairs=True,record=after)
    assert request_losses(enc.requests,word) == 0
    assert set(read_old(enc,word).values()) == {int(sign > 0)}
    assert list(map(len,after["excluded_by_round"])) == [2*len(enc.guards)]
    stats = len(enc.graph),len(enc.conflicts),after["components"],2*len(enc.guards)
    return enc,stats


def received_work(sign):
    enc,stats = word_comparison(2,sign,check_predecessor=True)
    tables,_ = mandatory_requests(enc.requests)
    return stats,table_rows(switched(tables,52713)[0])


def chain_of_deductions(k):
    # Keep the host and all cube-cut conflicts. Replace the old literal pairs
    # by a seed within the first cycle and an implication between successive cycles.
    formula = [(v,1+v%k) for v in range(1,k+1) for _ in range(2)]
    enc = guarded_host(formula,paired_cuts=True)
    pairs = list(enc.conflicts.values())[:len(enc.guards)]
    phases = [[enc.names[e] for e in p.options] for p in enc.variables.values()]
    pairs.append((phases[0][0],phases[0][2]))
    pairs.extend((before[1],after[0]) for before,after in zip(phases,phases[1:]))
    assert len({e for p in pairs for e in p}) == 2*len(pairs)
    remaining,rounds = remove_implied_conflicts(enc.graph,dict(enumerate(pairs)))
    assert list(map(len,rounds)) == [2*len(enc.guards),2]+[1]*(k-1)
    assert set(rounds[1]) == {phases[0][0],phases[0][2]}
    assert [r[0] for r in rounds[2:]] == [p[0] for p in phases[1:]]
    match = matching_queries(remaining)({})
    assert not any(a in match and b in match for a,b in pairs)
    return len(enc.graph),[len(r) for r in rounds]


def arbitrary_word_gap():
    rng = Random(2026120601)
    formula = [literal_row((1,2,3),h) for h in (0,2,3,5,7)]
    enc = guarded_host(formula,paired_cuts=True)
    assert nx.is_bipartite(enc.graph) and nx.is_biconnected(enc.graph) and nx.check_planarity(enc.graph)[0]
    assert (len(enc.graph),len(enc.graph.edges),len(enc.requests)) == tuple(j*len(formula) for j in (46,69,53))
    assert check_host_path_decomposition(enc) <= 51
    diagnostic = {}
    assert projected_matching_word(signed_odd_price(enc.requests,[1]*len(enc.requests)),condition_pairs=True,
                                   record=diagnostic) is None
    assert len(diagnostic["infeasible_projection"]) == 3 and not any(diagnostic["infeasible_projection"].values())
    tables,places = mandatory_requests(enc.requests)
    work = table_rows(tables)
    assert len(work) == 679*len(formula)
    system = NominationRegions(signed_tables(work))
    count = 0
    for bits in product((0,1),repeat=3):
        old = dict(enumerate(bits,1))
        logical = extend_old(enc,old)
        full = consistent_work_word(places,system,logical)
        assert loss(work,full) == request_losses(enc.requests,logical) == loss(formula,old)
        for n in (0,1,2,5,40,160,512):
            edited = dict(full)
            for v in rng.sample(sorted(edited),n):
                edited[v] ^= 1
            rounded = read_ports(places,edited)
            assert loss(formula,read_old(enc,rounded)) <= request_losses(enc.requests,rounded) <= loss(work,edited)
            count += 1
    split = split_work(work)
    ring = encode(split)
    raw = ring.extend(lift_split_work(work,full))
    assert len(ring.rows) == 200*len(work)
    for n in (0,1,3,11,119,1406):
        edited = dict(raw)
        for v in rng.sample(sorted(edited),n):
            edited[v] ^= 1
        split_word = ring.decode(edited)
        rounded_work = rounded_split_work(work,split_word)
        req = read_ports(places,rounded_work)
        s = loss(split,split_word)
        assert loss(formula,read_old(enc,req)) <= request_losses(enc.requests,req) <= loss(work,rounded_work) <= 2*s
        assert s <= 2*loss(ring.rows,edited)
    return len(enc.graph),len(work),len(ring.rows),count,check_host_path_decomposition(enc)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words",type=Path)
    parser.add_argument("--check-words",type=Path)
    args = parser.parse_args()
    print("Cube guard endpoint table",guard_prices())
    print("Ordered matching implications and two-edge cuts",cut_implications())
    for size in (2,3,4,8):
        print("Matching words on opposite signed sources",size,
              [word_comparison(size,sign,check_predecessor=size <= 4)[1] for sign in (1,-1)])
    print("Parallel deletion rounds on connected examples",[chain_of_deductions(k) for k in (2,3,6,12)])
    print("Pointwise optimum controls through both bipartite work words",opposite_optima(paired_cuts=True))
    print("Complete and damaged work and raw assignments",arbitrary_word_gap())
    if args.write_words:
        data = {str(s):actual_pair(s,received_work,condition_pairs=True)[1] for s in (1,-1)}
        args.write_words.write_text(json.dumps(data,indent=2)+"\n")
    if args.check_words:
        data = json.loads(args.check_words.read_text())
        for sign in (1,-1):
            print("Independent original clause counts",sign,direct_checks(sign,data[str(sign)],paired_cuts=True))
