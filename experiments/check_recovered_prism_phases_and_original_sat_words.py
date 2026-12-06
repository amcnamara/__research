"""Check the hidden prism coordinates, source identities and literal raw words."""

from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import product
import json

from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_matching_and_shared_characters_on_the_hidden_prism import physical_comparison
from check_named_one_seed_horn_certificates import record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from complete_folded_prices_from_three_bipartite_horn_matchings import cheapest_matching_color
from complete_folded_prices_from_three_bipartite_horn_matchings import received_matching_labels
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from marked_cographic_syndromes_on_antipodal_horn_regions import signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import split_work
from pair_projections_of_matchings_on_signed_horn_requests import received_matching_graph
from recovering_the_old_formula_from_signed_prism_conflicts import (
    independent_majority_word, prism_center_word, rail_cycles, read_frame, read_prism_source,
)
from signed_nomination_conflicts_on_a_circular_ladder import occurrence_formula, prism_requests


def mixed_triples(groups):
    return tuple(literal_row((3*i+1,3*i+2,3*i+3),h) for i in range(groups) for h in (0,1,2,4,7))


def hidden_requests(rows,seed):
    cloned,_ = occurrence_formula(rows)
    host = prism_requests(cloned,separate_boundaries=True)
    requests,_ = disguise(host.requests,seed)
    return signed_odd_price(requests,[1]*len(requests))


def phase_checks():
    rows = mixed_triples(1)
    price = hidden_requests(rows,181713)
    graph,pairs = received_matching_graph(price)
    top,bottom = rail_cycles(graph)
    successes = 0
    trials = 0
    for a,b in ((top,bottom),(bottom,top)):
        for step in (-1,1):
            A,B = a[::step],b[::step]
            for i in range(len(A)):
                decoded = read_frame(graph,pairs,A[i:]+A[:i],B[i:]+B[:i],len(rows))
                if decoded is not None:
                    assert decoded.original == rows
                    successes += 1
                trials += 1
    assert successes == len(top) and trials == 4*len(top)
    # Every clone triple is proper. Folding its five-cycle back would repeat an old site.
    bad = ((1,1,2),(2,3,3),(1,2,3),(1,2,3),(1,2,3))
    assert read_prism_source(hidden_requests(bad,181714)) is None
    switched = pairs.copy()
    a,b = list(switched)[:2]
    x,y = switched[a]
    z,w = switched[b]
    switched[a],switched[b] = (x,w),(z,y)
    assert all(read_frame(graph,switched,A[::d],B[::d],len(rows)) is None
               for A,B in ((top,bottom),(bottom,top)) for d in (-1,1))
    return trials,successes


def source_checks():
    reports = []
    for k in (1,2,6,12):
        rows = mixed_triples(k)
        old,_ = disguise(rows,57511+k)
        price = hidden_requests(old,57599+k)
        decoded = read_prism_source(price)
        assert decoded.original == tuple(old)
        word = independent_majority_word(decoded.original)
        assert not loss(old,word)
        assert prism_center_word(price)[1] == 0
        cost = cheapest_matching_color(price)[1]
        assert cost > 0
        reports.append((k,len(word),len(decoded.prism.graph),cost))
    cube = tuple(literal_row((1,2,3),h) for h in range(8))
    no = split_work(cube)
    price = hidden_requests(no,61671)
    decoded = read_prism_source(price)
    assert decoded.original == tuple(no)
    d = prism_center_word(price)[1]
    assert 1 <= d <= 13*len(no)//110
    return reports,(len(no),d)


def high_repetition_checks():
    # One planted old cell whose conditional-mean choices strand its positive triple.
    cell = ((-5,-1,6),(3,4,-2),(-4,-6,5),(1,2,3),(-4,-2,-1),
            (5,-3,-6),(1,-3,-4),(6,-2,5),(4,2,-1),(-5,-3,6))
    plant = {v:int(v!=4) for v in range(1,7)}
    assert not loss(cell,plant)
    degree = Counter(abs(v) for row in cell for v in row)
    assert set(degree.values())=={5}
    frequencies = Counter(v for row in cell for v in row)
    majority = {v:int(frequencies[v]>frequencies[-v]) for v in degree}
    assert [loss(cell,w) for w in (dict.fromkeys(degree,0),dict.fromkeys(degree,1),
                                   majority,{v:1-b for v,b in majority.items()})] == [1,1,1,2]
    for copies in (1,2,5,30):
        rows = tuple(tuple(v+6*j if v>0 else v-6*j for v in row) for j in range(copies) for row in cell)
        word = independent_majority_word(rows)
        assert not any(word.values()) and loss(rows,word)==copies
        if copies<=2:
            p = hidden_requests(rows,43171+copies)
            assert read_prism_source(p).original == rows and prism_center_word(p)[1]==copies
    assert min(loss(cell,dict(zip(range(1,7),bits))) for bits in product((0,1),repeat=6)) == 0
    exponent = 25+(71*25+35)*(2**25-1)
    # Each bound controls every independent tagged-copy tie with the corresponding mean mass.
    limits = ((14003846153846154,33100),(210000000000000000,1655000))
    for repetition,denominator in limits:
        mean = Fraction(repetition,denominator)
        assert mean/2 > exponent+3500
        chi = 4/mean + Fraction(2,2**100)
        assert chi < Fraction(1,10**9)
        variation = 15*chi+Fraction(200,2**25)
        fair = Fraction(27065987806868645,2**58)
        assert fair - variation/2 - Fraction(1,10**9) > Fraction(3,32)
    return len(cell),exponent,limits


def hidden_full_words():
    source = mixed_triples(1)
    cloned,_ = occurrence_formula(source)
    enc = prism_requests(cloned,separate_boundaries=True)
    tables,_ = mandatory_requests(enc.requests)
    work = table_rows(tables)
    raw,_ = disguise(encode(split_work(work)).rows,521341)
    del _
    assert len(raw) == 1655000
    reports = {}
    outputs = {}
    for name,solver in (("prism",prism_center_word),("color",cheapest_matching_color)):
        info = {}
        word,labels = received_matching_labels(raw,solver,record=info)
        cost = loss(raw,word)
        assert (cost == 0) == (name == "prism")
        assert info["sites"] == 993000 and info["profile"] == (993000-cost,0,cost)
        reports[name] = record_signed_word(raw,word,cost)
        outputs[name] = word,labels
        print("Signed raw recovery",name,cost,flush=True)
    return raw,outputs,reports


if __name__=="__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--words",action="store_true",help="replay the signed raw and native archive")
    parser.add_argument("--write-words",action="store_true",help="write a fresh packed word archive")
    args = parser.parse_args()
    print("Shift, reversal, rail-swap and wrong identification",phase_checks(),flush=True)
    print("Hidden source words, color prices and opposite promise",source_checks(),flush=True)
    print("A satisfiable missed source and two full-registration costs",high_repetition_checks(),flush=True)
    if args.words or args.write_words:
        raw,outputs,reports = hidden_full_words()
        site,native = physical_comparison(raw,outputs)
        print("Complete raw, bare and decorated words",site,{p:r["unsatisfied"] for p,r in reports.items()},
              {k:[f["unsatisfied"] for f in r.values()] for k,r in native.items()},flush=True)
        archive = {"raw":reports,"native":native,"site":site}
        path = Path(__file__).with_name("acquired_old_prism_center_and_matching_native_words.json")
        if args.write_words:
            path.write_text(json.dumps(archive,indent=2)+"\n")
        else:
            assert archive == json.loads(path.read_text())
