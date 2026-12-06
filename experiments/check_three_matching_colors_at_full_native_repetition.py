"""Test the three-color rule on a cubic raw NO and its complete folded price."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import json
from pathlib import Path

import networkx as nx

from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from complete_folded_prices_from_three_bipartite_horn_matchings import cheapest_matching_color
from complete_folded_prices_from_three_bipartite_horn_matchings import received_color_labels
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from marked_cographic_syndromes_on_antipodal_horn_regions import signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import split_work
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters
from projected_clause_labels_on_the_compact_sat_source import ClauseLabelSource, power_enclosure, tuple_price_enclosure


def cyclic_cube():
    edges = [(v,v^d) for d in (1,2,4) for v in range(8) if not v & d]
    pairs = []
    for d,transverse in ((1,4),(2,1),(4,2)):
        for side in (False,True):
            a,b = [j for j,(v,w) in enumerate(edges) if v^w == d and bool(v & transverse) == side]
            pairs.append((a,b))
    return edges,pairs


def cube_certificate():
    edges,pairs = cyclic_cube()
    match_costs = Counter()
    allowed_ports = set()
    minimum = 16
    for mask in range(1<<12):
        chosen = {i for i in range(12) if mask >> i & 1}
        degrees = Counter(v for i in chosen for v in edges[i])
        conflicts = sum(a in chosen and b in chosen for a,b in pairs)
        inner_loss = sum(degrees[v] != 1 for v in range(1,8))
        minimum = min(minimum, inner_loss+conflicts)
        if not inner_loss:
            assert degrees[0] == 1
            match_costs[conflicts] += 1
            if conflicts == 1:
                allowed_ports.update(w for j in chosen for v,w in [edges[j]] if v == 0)
    assert minimum == 1 and match_costs == {1:6,2:3} and allowed_ports == {1,2,4}
    return minimum,dict(sorted(match_costs.items()))


def cube_host(size):
    """A cube, or a circular ladder with a punctured cube substituted at each black vertex."""
    edges,pairs = cyclic_cube()
    graph = nx.Graph()
    if size == 1:
        blocks = [edges]
    else:
        base = nx.circular_ladder_graph(size)
        color = nx.bipartite.color(base)
        black = sorted(v for v in base if color[v])
        blocks = []
        for i,v in enumerate(black):
            outside = dict(zip((1,2,4),sorted(base[v]),strict=True))
            def endpoint(vertex):
                return 2*size+7*i+vertex-1
            blocks.append([(endpoint(a) if a else outside[b],endpoint(b)) for a,b in edges])
    pairs_by_name = []
    for block in blocks:
        labels = []
        for a,b in block:
            assert not graph.has_edge(a,b)
            name = graph.number_of_edges()+1
            graph.add_edge(a,b,name=name)
            labels.append(name)
        pairs_by_name.extend((labels[a],labels[b]) for a,b in pairs)
    requests = [tuple(sorted(graph[v][w]["name"] for w in graph[v])) for v in sorted(graph)]
    requests.extend((a,b,i) for i,(a,b) in enumerate(pairs_by_name,1+graph.number_of_edges()))
    assert len(graph) == 8*size and len(requests) == 14*size
    return graph,requests


def connected_controls():
    result = []
    for size in (1,4,6,12,30):
        graph,requests = cube_host(size)
        assert nx.node_connectivity(graph) == 3 and nx.check_planarity(graph)[0]
        assert nx.is_bipartite(graph) and {d for _,d in graph.degree} == {3}
        record = {}
        word,lost,_ = cheapest_matching_color(signed_odd_price(requests,[1]*len(requests)),record)
        literal = sum(sum(word[e] for e in row) != 1 for row in requests)
        assert size <= lost == literal <= 2*size
        assert sum(record["costs"]) <= 6*size and record["costs"][record["selected"]] == lost
        result.append((size,lost,record["costs"]))
    return result


def price_bounds():
    cutoff = Fraction(3,32)
    error = Fraction(32,2**25)
    h = Fraction(27065987806868645,2**58)
    threshold = (h-cutoff+error)/h
    base = Fraction(17749,17750)
    assert power_enclosure(base,113718,70)[0] > threshold > power_enclosure(base,113719,70)[1]
    assert (10**10*18205000)//13 == 14003846153846153
    cases = ((8520,1,121894,122119),(17040,1,243792,244241),
             (198600,17,167139,167447),(21846000,13,24042817,24087039))
    result = []
    for n,k,last_pass,first_fail in cases:
        counts = n-k,0,k
        last,following,before,first = [tuple_price_enclosure(counts,u) for u in
                                       (last_pass,last_pass+1,first_fail-1,first_fail)]
        assert last[1]+error < cutoff < following[0]+error
        assert before[1]-error < cutoff < first[0]-error
        result.append((Fraction(k,n),last_pass,first_fail,float(last[1]),float(first[0])))
    return result


def repeat_tie_controls():
    checks = 0
    for profiles in product(((0,0,0),(0,0,2),(0,2,2)),repeat=3):
        mass = Fraction()
        for choices in product(*profiles):
            atoms = Counter()
            for draws in product(range(5),repeat=3):
                atoms[tuple(int(x<k) for x,k in zip(draws,choices))] += 1
            mass += Fraction(sum(n*n for n in atoms.values()),27*5**6)
        expected = prod(1-Fraction(12*p.count(2),25*len(p)) for p in profiles)
        assert mass == expected
        checks += 1
    return checks


def received_word(seed, *, packets=False):
    _,requests = cube_host(1)
    tables,_ = mandatory_requests(requests)
    work = table_rows(tables)
    rows,_ = disguise(encode(split_work(work)).rows,seed)
    info = {}
    raw,labels = received_color_labels(rows,record=info)
    profile,majority,old_loss = ClauseLabelSource(rows).consensus(labels)
    assert len(work) == 142 and info["clauses"] == 28400
    assert majority == raw and profile == info["profile"] == (17040-old_loss,0,old_loss)
    assert loss(rows,raw) == old_loss == min(info["costs"]) and 1 <= old_loss <= 2
    shared = SharedRightCharacters(rows,preferred=raw)
    assert shared.word == raw and not shared.patched
    exceptional = [s for s,points in shared.representations.items() if len(points)>1]
    assert len(exceptional) == old_loss and all(len(shared.allowed[s])==6 for s in exceptional)
    if not packets:
        return info
    target = min(v for s,x in labels.items() for j,v in enumerate(s) if x >> j & 1 != raw[v])
    choices = {tuple(v-1 for v in s):c for s,c in labels.items()}
    policies = [choices,choices]
    words = {"raw":record_signed_word(rows,raw,old_loss)}
    for label,wanted in (("unforced",None),("conditioned",3)):
        _,_,total,d,native = physical(scopes(rows),policies,16,896,wanted,target=target-1,
                                      score=record_named_words)
        assert total == 240 and all(w["unsatisfied"] == d for w in native.values())
        assert d == (0 if wanted is None else 24)
        words[label] = native
    return info,words


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words",action="store_true")
    args = parser.parse_args()
    print("All 4,096 local words and positive-cost perfect matchings",cube_certificate())
    print("Cubic three-connected hosts",connected_controls())
    print("Certified full-law transition windows and mixed tie profiles",price_bounds(),repeat_tie_controls())
    archive = {}
    for seed in (8,74):
        stats,archive[str(seed)] = received_word(seed,packets=True)
        print("Shuffled raw reader, admissible ties and complete finite scores",seed,stats,
              [(s,{p:w["unsatisfied"] for p,w in row.items()}) for s,row in archive[str(seed)].items()
               if s != "raw"])
    path = Path(__file__).with_name("three_matching_colors_on_a_bipartite_raw_no.json")
    if args.write_words:
        path.write_text(json.dumps(archive,indent=2)+"\n")
    else:
        assert archive == json.loads(path.read_text())
