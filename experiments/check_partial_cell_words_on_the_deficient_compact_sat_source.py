"""Verify anonymous partial words, ordinary competitors and the full compact matching price."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx

from check_positive_probes_and_cyclic_ports_on_the_original_sat_verifier import (
    cyclic_rows, forced_odd_triangles, split_torus,
)
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_three_shore_kernel_words_on_the_original_sat_print import CELL, PORTS, triangle_host
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from partial_three_shore_sat_words_from_received_cell_choices import partial_matching_word
from positive_triple_probes_on_signed_cyclic_sat_matchings import positive_probe_matching
from projected_clause_labels_on_the_compact_sat_source import tuple_price_enclosure
from rainbow_matchings_in_the_compact_sat_source import printed_rows
from three_shore_exact_covers_from_equal_kernel_columns import best_restricted_word


def greedy_packing(model, order, start=()):
    chosen = set(start)
    touched = [{model.triples[e][s] for e in chosen} for s in range(3)]
    for e in order:
        if not any(v in shore for v,shore in zip(model.triples[e],touched,strict=True)):
            chosen.add(e)
            for v,shore in zip(model.triples[e],touched,strict=True):
                shore.add(v)
    return chosen


def price(hist, u):
    eta = Fraction(1,2**25)
    lo,hi = tuple_price_enclosure(hist,u,52)
    return lo-55*eta-eta**2/(4*(1-eta)),hi+55*eta


def source_only_42():
    q,triples,_ = cyclic_rows(forced_odd_triangles())
    raw,_ = transformed(printed_rows(q,triples),Random(26))
    result = partial_matching_word(raw)
    model = result.cells.model
    assert result.deficiency==2 and result.histogram==(3400,2,0)
    assert positive_probe_matching(q,model.triples).status=="infeasible"
    restricted,maximum_word = best_restricted_word(raw)
    order = range(3*q)
    greedy = greedy_packing(model,order)
    augmented = greedy_packing(model,order,result.packing)
    competitors = (model.old_word(result.packing),model.old_word(greedy),model.old_word(augmented),
                   maximum_word,model.source.robust_word().word)
    words = (result.word,result.layer_word,*competitors)
    raw_costs = [literal_score(raw,w) for w in words]
    assert raw_costs[:3]==[2,4,36]
    print("signed 42-cell raw, repaired/layer/empty/plain packing/augmented packing/restricted/flow",
          raw_costs,flush=True)
    for decor in (False,True):
        scores = [complete_native(raw,w,decor) for w in words]
        assert [x[2] for x in scores]==raw_costs
        print("direct native",decor,scores,flush=True)
    histograms = [result.histogram,model.source.labels.consensus(result.layer_labels)[0]]
    histograms += [model.source.labels.consensus(model.source.labels.nearest_labels(w))[0] for w in competitors]
    for u in (10000,30000,50000000001):
        prices = [price(h,u) for h in histograms]
        if u==10000:
            assert prices[0][1]<Fraction(3,32) and prices[1][1]<Fraction(3,32)<prices[2][0]
        elif u==30000:
            assert prices[0][1]<Fraction(3,32)<prices[1][0]
        else:
            assert prices[0][0]>Fraction(3,32)
        print("all moments and printing tolerance",u,[(round(float(a),10),round(float(b),10)) for a,b in prices],flush=True)
    return result,competitors


if __name__=="__main__":
    source_only_42()
