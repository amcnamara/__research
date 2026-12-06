"""Compare two legal-corner words on identical native clauses and check the cubic gap map."""

from collections import Counter
from itertools import combinations, product
import argparse
import json
from pathlib import Path
from random import Random

import networkx as nx

from a_received_common_orientation_for_signed_nomination_costs import common_orientation_word
from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_antipodal_region_gap_on_signed_ternary_requests import read_old as read_ports
from check_cographic_unmarked_horn_gap_and_fano_target import request_losses
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from guarded_cubic_matching_hosts_for_positive_horn_conflicts import extend_old, guarded_host, read_old
from independent_separating_parities_for_two_scope_sat import read_scopes
from many_retained_horn_heads_on_a_direct_signed_split import lift_split_work, rounded_split_work
from marked_cographic_syndromes_on_antipodal_horn_regions import signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import acquire_regional_horn_heads, split_work
from pair_projections_of_matchings_on_signed_horn_requests import matching_queries, projected_matching_word
from pair_projections_of_matchings_on_signed_horn_requests import projected_nomination_word
from recovering_two_nomination_modes_from_signed_horn_pins import two_mode_word
from signed_regular_circuits_for_antipodal_horn_words import marked_regular_word
from ternary_edge_factors_from_signed_sat_clauses import signed_tables
from weighted_joins_at_shared_signed_horn_orientations import block_price_word


def cube_projections():
    graph = nx.complete_graph(4)
    names = {}
    for i,(a,b) in enumerate(graph.edges,1):
        graph[a][b]["name"] = i
        names[a,b] = i
    match = matching_queries(graph)
    perfect = [frozenset((names[a,b],names[c,d])) for (a,b),(c,d) in combinations(graph.edges,2)
               if len({a,b,c,d}) == 4]
    schemas = atoms = missing = 0
    for mask in range(64):
        sites = tuple(i for i in range(1,7) if mask >> (i-1) & 1)
        projections = {tuple(int(v in p) for v in sites) for p in perfect}
        for word in product((0,1),repeat=len(sites)):
            local = dict(zip(sites,word))
            hull = all(match({v:local[v] for v in scope}) is not None for k in (1,2)
                       for scope in combinations(sites,k))
            actual = (match(local) is not None)
            assert actual == (word in projections)
            assert not actual or hull
            if len(projections) <= 2:
                assert actual == hull
            missing += hull and not actual
            atoms += 1
        schemas += 1
    star = [names[0,j] for j in (1,2,3)]
    assert match(dict.fromkeys(star,0)) is None
    assert all(match(dict.fromkeys(pair,0)) is not None for pair in combinations(star,2))
    assert len({tuple(int(v in p) for v in star[:2]) for p in perfect}) == 3
    return schemas,atoms,missing


def local_guards():
    result = {}
    edges = ((0,6),(0,7),(0,1),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5))
    for bits in product((0,1),repeat=len(edges)):
        counts = [sum(b for b,e in zip(bits,edges) if v in e) for v in range(6)]
        key = bits[:2]
        loss_here = sum(c != 1 for c in counts)
        result[key] = min(result.get(key,6), loss_here)
        if all(c % 2 for c in counts):
            assert bits[2] and bits[0] == bits[1]
    assert result == {(0,0):0, (0,1):1, (1,0):1, (1,1):1}
    return result


def all_five_occurrence_cycle_budgets():
    """Check the repair on every choice of ten cycle edges and ten guard sockets."""
    full = (1 << 10)-1
    even = sum(1 << i for i in range(0,10,2))
    odd = full ^ even
    guards = [(s & 3).bit_count()+sum(bool(s & (3 << i)) for i in (2,4,6,8)) for s in range(full+1)]
    small = Counter()
    for cycle in range(full+1):
        previous = ((cycle << 1) & full) | (cycle >> 9)
        bad_zero = full ^ (cycle ^ previous)
        bad_one = cycle | previous
        missing = min((even & ~cycle).bit_count(), (odd & ~cycle).bit_count())
        for sockets,price in enumerate(guards):
            loss_here = price+((sockets & bad_one) | (~sockets & bad_zero)).bit_count()
            if loss_here < 2:
                assert missing <= loss_here
                small[loss_here,missing] += 1
    return (full+1)**2, dict(small)


def binary_source(size, sign):
    if size == 2:
        return [(-1,2),(1,-2),(sign,2*sign)]
    return [(-v,1+v%size) for v in range(1,size+1)]+[(sign,2*sign)]


def host_control(size,sign):
    enc = guarded_host(binary_source(size,sign))
    assert nx.check_planarity(enc.graph)[0] and nx.is_connected(enc.graph)
    price = signed_odd_price(enc.requests,[1]*len(enc.requests))
    diagnostic = {}
    word, lost, _ = projected_matching_word(price,record=diagnostic)
    bits = read_old(enc,word)
    assert not lost and request_losses(enc.requests,word) == 0
    assert set(bits.values()) == {int(sign > 0)}
    if size <= 4:
        for older in (common_orientation_word,marked_regular_word,block_price_word):
            assert older(price) is None
    return enc, (len(enc.graph),len(enc.conflicts),len(enc.requests),diagnostic["bridges"],
                 diagnostic["components"],diagnostic["clauses"],sum(bits.values()))


def received_work(sign):
    enc, info = host_control(2,sign)
    tables, _ = mandatory_requests(enc.requests)
    shuffled, _ = switched(tables,52713)
    work = table_rows(shuffled)
    return info, work


def work_pair(sign):
    info,work = received_work(sign)
    tables = signed_tables(work)
    scores = []
    for solve in (two_mode_word,projected_nomination_word):
        word,score,_ = solve(tables,rows=work)
        assert loss(work,word) == score
        scores.append(score)
    assert scores == [96,0]
    return info,len(work),scores


def actual_pair(sign, received=received_work, *, condition_pairs=False, joint=False):
    info,work = received(sign)
    raw, _ = disguise(encode(split_work(work)).rows,69921+sign)
    counts = Counter(raw)
    wanted = []
    maps = []
    raw_words = []
    totals, _, incident = read_scopes(counts)
    if condition_pairs or joint:
        assert acquire_regional_horn_heads(counts,conflicts=True) is None
    if joint:
        assert acquire_regional_horn_heads(counts,condition_pairs=True) is None
    method = "joint_conflicts" if joint else "condition_pairs" if condition_pairs else "conflicts"
    for flag in ("modes",method):
        _, (schedule,labels,switches,d), _ = acquire_regional_horn_heads(counts,**{flag:True})
        missing, _ = check_choices(raw,schedule,switches,labels)
        assert len(missing) == d
        word = {}
        for v,near in incident.items():
            high, = (s for s in near if totals[s] == 3)
            word[v] = labels[high] >> high.index(v) & 1
        raw_words.append(record_signed_word(raw,word,loss(raw,word)))
        wanted.append(missing)
        maps.append({tuple(v-1 for v in scope): corner for scope,corner in labels.items()})
    assert wanted[0] and not wanted[1] and raw_words[0]["unsatisfied"] > 0 and raw_words[1]["unsatisfied"] == 0
    baseline, acquired = physical(scopes(raw),[maps[0]]*2,16,896,3,target=min(wanted[0])-1,
                                  score=record_named_words,comparison=[maps[1]]*2)[-1]
    for format in ("bare","decorated"):
        assert baseline[format]["signed_clause_sha256"] == acquired[format]["signed_clause_sha256"]
        assert baseline[format]["unsatisfied"] == 24 and acquired[format]["unsatisfied"] == 0
    baseline["signed_ring"], acquired["signed_ring"] = raw_words
    return info, {"qhorn":baseline,"matching":acquired}


def check_host_path_decomposition(enc):
    pieces = []
    variables = list(enc.variables.values())
    for i,clause in enumerate(enc.clauses):
        if i < len(variables):
            pieces.append(variables[i])
        pieces.append(clause)
    assert len(pieces) == len(variables)+len(enc.clauses)
    guards = {g[0]:g for g in enc.guards}
    bags = []
    for i,piece in enumerate(pieces):
        bag = set(piece.vertices) | {pieces[i-1].sockets[1],pieces[-1].sockets[1]}
        for v in piece.sockets[::2]:
            a,b = enc.sockets[v]
            bag.update(guards[b if a == v else a])
        bags.append(bag)
    positions = {}
    covered_edges = set()
    for i,bag in enumerate(bags):
        for v in bag:
            positions.setdefault(v,[]).append(i)
            covered_edges.update((min(v,w),max(v,w)) for w in enc.graph[v] if w in bag)
    assert set(positions) == set(enc.graph)
    assert all(len(ix) == ix[-1]-ix[0]+1 for ix in positions.values())
    assert covered_edges == set(enc.names)
    return max(map(len,bags))-1


def consistent_work_word(places, system, logical):
    word = {abs(p):logical[v] ^ (p < 0) for v,group in places.items() for p in group}
    for ports,region in system.regions:
        word.update(region.solve({p:word[p] for p in ports}))
    return word


def opposite_optima(*, paired_cuts=False):
    cube = tuple(literal_row((1,2,3),k) for k in range(8))
    results = []
    for source in (cube,cube[:-1]+(cube[0],)):
        expected = int(source == cube)
        assert min(loss(source,dict(enumerate(bits,1))) for bits in product((0,1),repeat=3)) == expected
        formula = split_work(source)
        assert set(Counter(abs(v) for row in formula for v in row).values()) == {5}
        bits = lift_split_work(source,{1:1,2:1,3:1})
        enc = guarded_host(formula,paired_cuts=paired_cuts)
        width = check_host_path_decomposition(enc)
        assert width <= (51 if paired_cuts else 41)
        logical = extend_old(enc,bits)
        tables,places = mandatory_requests(enc.requests)
        work = table_rows(tables)
        full = consistent_work_word(places,NominationRegions(signed_tables(work)),logical)
        assert loss(formula,bits) == request_losses(enc.requests,logical) == loss(work,full) == expected
        assert read_old(enc,logical) == bits
        results.append((len(formula),len(enc.requests),len(work),width,expected))
    return results


def gap_check():
    formula = [literal_row((1,2,3),j) for j in (0,2,3,5,7)]
    enc = guarded_host(formula)
    assert nx.check_planarity(enc.graph)[0] and len(enc.graph) == 36*len(formula)
    assert check_host_path_decomposition(enc) <= 41
    assert len(enc.graph.edges) == 54*len(formula) and len(enc.requests) == 39*len(formula)
    assert len({v for pair in enc.conflicts.values() for v in pair}) == 2*len(enc.conflicts)
    price = signed_odd_price(enc.requests,[1]*len(enc.requests))
    diagnostic = {}
    assert projected_matching_word(price,record=diagnostic) is None
    assert set(diagnostic["infeasible_projection"].values()) == {0}
    tables,occurrences = mandatory_requests(enc.requests)
    work = table_rows(tables)
    assert len(work) == 519*len(formula) and max(map(len,occurrences.values())) == 3
    system = NominationRegions(signed_tables(work))
    rng = Random(832668)
    edits = 0
    for values in product((0,1),repeat=3):
        bits = dict(enumerate(values,1))
        logical = extend_old(enc,bits)
        assert request_losses(enc.requests,logical) == loss(formula,bits)
        full = consistent_work_word(occurrences,system,logical)
        assert loss(work,full) == loss(formula,bits)
        for changes in (0,1,2,4,12,40,256,500):
            edited = dict(full)
            for v in rng.sample(sorted(edited),changes):
                edited[v] ^= 1
            rounded = read_ports(occurrences,edited)
            failed = request_losses(enc.requests,rounded)
            assert loss(formula,read_old(enc,rounded)) <= failed <= loss(work,edited)
            edits += 1
    split = split_work(work)
    ring = encode(split)
    raw = ring.extend(lift_split_work(work,full))
    assert len(ring.rows) == 200*519*len(formula)
    for changes in (0,1,5,18,191,1376):
        edited = dict(raw)
        for v in rng.sample(sorted(edited),changes):
            edited[v] ^= 1
        split_word = ring.decode(edited)
        work_word = rounded_split_work(work,split_word)
        rounded = read_ports(occurrences,work_word)
        req = request_losses(enc.requests,rounded)
        f,w,s,r = loss(formula,read_old(enc,rounded)),loss(work,work_word),loss(split,split_word),loss(ring.rows,edited)
        assert f <= req <= w <= 2*s and s <= 2*r
    return len(enc.requests),len(work),len(ring.rows),edits,diagnostic["infeasible_projection"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-words", type=Path, help="write both independently scored pairs of named words")
    parser.add_argument("--gap", action="store_true", help="validate the full five-occurrence reduction")
    args = parser.parse_args()
    print("All projections of a three-mode matching block",cube_projections())
    print("All 1024 assignments inside a cubic connector",local_guards())
    for sign in (1,-1):
        print("Competing words on the same signed work clauses",sign,work_pair(sign))
    if args.native_words:
        archive = {}
        for sign in (1,-1):
            info,got = actual_pair(sign)
            archive[str(sign)] = got
            print("Same signed input and both named native numerators",sign,info,
                  {k:[(v["clauses"],v["unsatisfied"]) for v in rec.values()] for k,rec in got.items()})
        args.native_words.write_text(json.dumps(archive,indent=2)+"\n")
    if args.gap:
        print("All socket and cycle words at five occurrences",all_five_occurrence_cycle_budgets())
        print("One and zero loss on the complete five-occurrence request and work words",opposite_optima())
        print("Five-occurrence cubic reduction on complete returned and perturbed words",gap_check())
