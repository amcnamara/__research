"""Price arbitrary assignments on three-connected prisms of a fixed size per source length."""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx

from check_antipodal_region_gap_on_signed_ternary_requests import read_old as read_ports
from check_cographic_unmarked_horn_gap_and_fano_target import request_losses
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_pair_conflict_matchings_and_the_original_horn_words import consistent_work_word
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from many_retained_horn_heads_on_a_direct_signed_split import lift_split_work, rounded_split_work
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import split_work
from signed_nomination_conflicts_on_a_circular_ladder import extend_prism, occurrence_formula, prism_requests
from signed_nomination_conflicts_on_a_circular_ladder import read_occurrences, read_prism
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def border_controls():
    prices = {}
    for t0,b0,t1,b1,t2,b2,r1,r2,s0,s1,s2 in product((0,1),repeat=11):
        rows = ((t0,t1,r1),(b0,b1,r1),(t1,t2,r2),(b1,b2,r2),
                (t0,b0,s0),(t1,b2,s1),(b1,t2,s2))
        score = sum(sum(r)!=1 for r in rows)
        prices[t0,b0] = min(score,prices.get((t0,b0),7))
    assert prices == {(0,0):0,(0,1):1,(1,0):1,(1,1):1}
    # For each two-column block test all internal/border bits. The sum of
    # independent border prices is attained by separate side guards.
    by_budget = Counter()
    for r,s,t,b,lt,lb,rt,rb in product((0,1),repeat=8):
        vertex = ((r,t,lt),(r,b,lb),(s,t,rt),(s,b,rb))
        budget = prices[lt,lb]+prices[rt,rb]+sum(sum(row)!=1 for row in vertex)
        missing = min(2-r-s,2-t-b)
        assert missing <= budget
        by_budget[budget,missing] += 1
    return prices,sum(by_budget.values())


def grouping_controls():
    count = 0
    for signs in product((-1,1),repeat=5):
        # Project the five occurrences of one name onto the two polarity lists.
        rank = Counter()
        sites = []
        for s in signs:
            sites.append(rank[s])
            rank[s] += 1
        for bits in product((0,1),repeat=5):
            lost = [sum((s>0) == bits[v] and bits[v] != a for s,v in zip(signs,sites)) for a in (0,1)]
            drops = sum(x and not y for x,y in zip(bits,bits[1:]+bits[:1]))
            assert min(lost) <= drops
            count += 1
    return count


def read_all(formula, cloned, copies, enc, logical):
    signals = read_prism(enc,logical)
    old = read_occurrences(formula,cloned,copies,signals)
    return loss(formula,old),loss(cloned,signals),request_losses(enc.requests,logical)


def setup(formula):
    cloned,copies = occurrence_formula(formula)
    enc = prism_requests(cloned,separate_boundaries=True)
    m = len(formula)
    assert (len(enc.graph),len(enc.names),len(enc.conflicts),len(enc.requests)) == (100*m,150*m,51*m,151*m)
    assert nx.is_bipartite(enc.graph) and all(d==3 for _,d in enc.graph.degree())
    tables,places = mandatory_requests(enc.requests)
    work = table_rows(tables)
    assert len(work) == 1655*m
    return cloned,copies,enc,places,work,NominationRegions(signed_tables(work))


def full_checks():
    formula = [literal_row((1,2,3),j) for j in (0,2,3,5,7)]
    cloned,copies,enc,places,work,system = setup(formula)
    rng = Random(120626)
    perturbed = 0
    for bits in product((0,1),repeat=3):
        old = dict(enumerate(bits,1))
        signals = {c:old[v] for v,group in copies.items() for c in group}
        logical = extend_prism(enc,signals)
        full = consistent_work_word(places,system,logical)
        expected = loss(formula,old)
        assert read_all(formula,cloned,copies,enc,logical) == (expected,)*3
        assert loss(work,full) == expected
        for n in (0,1,2,6,48,340,1300):
            edited = dict(full)
            for site in rng.sample(sorted(edited),n):
                edited[site] ^= 1
            f,s,r = read_all(formula,cloned,copies,enc,read_ports(places,edited))
            assert f <= s <= r <= loss(work,edited)
            perturbed += 1
    for _ in range(64):
        random_word = {v:rng.randrange(2) for v in logical}
        f,s,r = read_all(formula,cloned,copies,enc,random_word)
        assert f <= s <= r
    split = split_work(work)
    ring = encode(split)
    raw = ring.extend(lift_split_work(work,full))
    assert len(ring.rows) == 331000*len(formula)
    for n in (0,2,11,56,331,2409):
        edited = dict(raw)
        for site in rng.sample(sorted(edited),n):
            edited[site] ^= 1
        split_word = ring.decode(edited)
        work_word = rounded_split_work(work,split_word)
        f,cl,r = read_all(formula,cloned,copies,enc,read_ports(places,work_word))
        s = loss(split,split_word)
        assert f <= cl <= r <= loss(work,work_word) <= 2*s and s <= 2*loss(ring.rows,edited)
    return len(enc.graph),len(work),len(ring.rows),perturbed


def opposite_optima():
    cube = tuple(literal_row((1,2,3),h) for h in range(8))
    reports = []
    previous = None
    for source in (cube,cube[:-1]+(cube[0],)):
        formula = split_work(source)
        old = lift_split_work(source,{1:1,2:1,3:1})
        cloned,copies,enc,places,work,system = setup(formula)
        edges = set(enc.graph.edges)
        if previous is not None:
            assert edges == previous
        previous = edges
        signals = {c:old[v] for v,group in copies.items() for c in group}
        logical = extend_prism(enc,signals)
        full = consistent_work_word(places,system,logical)
        target = int(source == cube)
        assert read_all(formula,cloned,copies,enc,logical) == (target,)*3
        assert loss(work,full) == target
        reports.append((len(formula),len(enc.graph),len(enc.requests),len(work),target))
    return reports


if __name__ == "__main__":
    print("All dedicated side words, two-column block prices and five-occurrence sign groupings",
          border_controls(),grouping_controls())
    print("Complete and damaged physical source words",full_checks())
    print("Identical prism scopes with exact opposite optima",opposite_optima())
