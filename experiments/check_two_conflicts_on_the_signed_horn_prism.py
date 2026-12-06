"""Test the two-conflict reader on the actual three-connected prism and original signed words."""

import argparse
from itertools import combinations, product
import json
from pathlib import Path

import networkx as nx

from check_cographic_unmarked_horn_gap_and_fano_target import request_losses
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_packed_two_edge_horn_words import direct_checks
from check_pair_conflict_matchings_and_the_original_horn_words import actual_pair, binary_source
from marked_cographic_syndromes_on_antipodal_horn_regions import signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from pair_projections_of_matchings_on_signed_horn_requests import joint_conflict_exclusions, matching_queries
from pair_projections_of_matchings_on_signed_horn_requests import projected_matching_word
from signed_nomination_conflicts_on_a_circular_ladder import prism_requests, read_prism


def enumerate_matchings(graph, free):
    if not free:
        yield frozenset()
        return
    v = min(free)
    for w in graph[v]:
        if w in free:
            for m in enumerate_matchings(graph,free-{v,w}):
                yield m | {graph[v][w]["name"]}


def exact_lookup():
    graph = nx.circular_ladder_graph(8)
    for i,(u,v) in enumerate(graph.edges,1):
        graph[u][v]["name"] = i
    def rail(i,side):
        return graph[8*side+i][8*side+(i+1)%8]["name"]
    target = rail(4,0)
    p = (target,rail(4,1))
    q = (rail(0,0),rail(1,1))
    matchings = list(enumerate_matchings(graph,set(graph)))
    counts = [sum(target in m and all(not set(pair)<=m for pair in c) for m in matchings)
              for c in ((),(p,),(q,),(p,q))]
    assert len(matchings) == 49 and counts == [14,1,13,0]
    assert nx.node_connectivity(graph) == 3
    # Independent finite oracle over complete matchings for overlapping two-pair tests.
    groups = []
    for j in range(8):
        groups.append((rail(j,0),rail(j,1)))
        groups.append((rail(j,0),rail((j+1)%8,1)))
    oracle = matching_queries(graph)
    checked = 0
    for a,b in combinations(groups,2):
        if set(a).isdisjoint(b):
            expected = {v for _,_,v in graph.edges.data("name") if not any(
                v in m and not set(a)<=m and not set(b)<=m for m in matchings)}
            assert joint_conflict_exclusions(graph,(a,b),oracle) == expected
            checked += 1
    return len(matchings),counts,checked


def compare(size,sign,*,baseline=True):
    enc = prism_requests(binary_source(size,sign))
    assert nx.is_bipartite(enc.graph) and nx.node_connectivity(enc.graph) == 3 and nx.check_planarity(enc.graph)[0]
    p = signed_odd_price(enc.requests,[1]*len(enc.requests))
    if baseline:
        rec = {}
        assert projected_matching_word(p,condition_pairs=True,record=rec) is None
        assert rec["excluded_by_round"] == [] and rec["components"] == 1 and rec["infeasible_projection"]
    rec = {}
    word,_,_ = projected_matching_word(p,joint=True,record=rec)
    assert request_losses(enc.requests,word) == 0
    assert set(read_prism(enc,word).values()) == {int(sign>0)}
    expected_pins = {enc.rail(j,s) for i,h in enc.guards for j in (i-1,i+h-1) for s in (0,1)}
    assert expected_pins <= set(rec["excluded_by_round"][0])
    return enc,(len(enc.graph),len(enc.conflicts),len(expected_pins),rec["components"])


def received(sign):
    enc,info = compare(2,sign)
    return info,table_rows(switched(mandatory_requests(enc.requests)[0],52713)[0])


def spurious_ternary_boundary():
    enc = prism_requests([(1,2,3)])
    p = signed_odd_price(enc.requests,[1]*len(enc.requests))
    rec = {}
    assert projected_matching_word(p,joint=True,record=rec) is None
    assert rec["infeasible_projection"] == dict.fromkeys(enc.options(*enc.clauses[0]),0)
    # Enumerate the independent segment matchings after removing the forbidden
    # boundary rails, and compare the fully feasible unary and binary relations.
    from pair_projections_of_matchings_on_signed_horn_requests import remove_implied_conflicts
    graph,_ = remove_implied_conflicts(enc.graph,enc.conflicts,joint=True)
    pieces = [list(enumerate_matchings(graph,set(vs))) for vs in nx.connected_components(graph)]
    exposed = {v for pair in enc.conflicts.values() for v in pair}
    covered = set()
    zeros = set()
    queries = list(combinations(sorted(exposed),2))
    successes = 0
    for opts in product(*pieces):
        matching = set().union(*opts)
        if any(a in matching and b in matching for a,b in enc.conflicts.values()):
            continue
        assert matching & exposed
        covered.update(matching)
        zeros.update(pair for pair in queries if matching.isdisjoint(pair))
        successes += 1
    assert covered == {v for _,_,v in graph.edges.data("name")}
    assert len(zeros) == len(queries)
    return successes,len(covered),len(zeros)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words",type=Path)
    parser.add_argument("--check-words",type=Path)
    args = parser.parse_args()
    print("Exact joint-pair exclusions from complete perfect matchings",exact_lookup())
    for size in (2,3,6):
        print("Actual opposite-sign three-connected graphs",size,[compare(size,s)[1] for s in (1,-1)])
    print("Every residual edge supported and all exposed pairs can both vanish",spurious_ternary_boundary())
    if args.write_words:
        data = {str(s):actual_pair(s,received,joint=True)[1] for s in (1,-1)}
        args.write_words.write_text(json.dumps(data,indent=2)+"\n")
    if args.check_words:
        data = json.loads(args.check_words.read_text())
        for s in (1,-1):
            print("Directly counted archived words",s,
                  direct_checks(s,data[str(s)],source_builder=prism_requests,expected_raw=52))
