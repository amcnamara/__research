"""Price merged conflict edges and isolated signs against the old exact receiver on the same clauses."""

from fractions import Fraction
from itertools import combinations
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import mirrored, scramble
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_joint_feature_prices_on_every_four_vertex_graph import two_shores
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import (
    EnumeratedFeatureReference, compile_independent_sets, read_vertices,
)
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from reading_independent_set_laws_from_numbered_prism_measurements import MeasuredIndependentSetReference, PrismConflictLaw


def all_small():
    pairs = tuple(combinations(range(4),2))
    visited = 0
    for mask in range(1 << len(pairs)):
        graph = nx.Graph()
        graph.add_nodes_from(range(4))
        graph.add_edges_from(e for i,e in enumerate(pairs) if (mask>>i)&1)
        for switch in (False,True):
            job = compile_independent_sets(graph,0)
            if switch:
                job = mirrored(job)
            h, ends = len(job.prism), tuple(job.prism.edges())
            columns, target = [0]*(h+12*len(ends)), 0
            for k,(support,b) in enumerate(scramble(job.checks,6007+mask)):
                for i in support:
                    for v in job.features[i]:
                        columns[v] ^= 1<<k
                target |= b<<k
            model = PrismConflictLaw(SimpleNamespace(n=h,field=0,ends=ends),columns,target)
            assert model.constant == job.ground_factor and model.activity == (1,)*4
            coordinates = [(model.group_of[f][0], model.group_of[f][1]^offset) for f,offset in job.decoding]
            assert {g for g,_ in coordinates} == set(range(4))
            for bits in range(16):
                phases = {g:((bits>>v)&1)^d for v,(g,d) in enumerate(coordinates)}
                chosen = {g for g in model.graph if phases[g] == model.occupied[g]}
                legal = not any(u in chosen and v in chosen for u,v in model.graph.edges)
                assert legal == (not any((bits>>u)&(bits>>v)&1 for u,v in graph.edges))
                truth = two_shores(job,bits)
                counts = sum(amount for cost,amount in truth if cost == model.floor)
                assert counts == model.constant*legal
                visited += 1
    print("four-vertex signed graphs, shores and exact sectors",visited,flush=True)


def named(decorated):
    job = compile_independent_sets(nx.star_graph(3),0,4)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=317701+int(decorated))
    reader = NumberedFewFieldSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(392717)))
    weight = grid_weight(COLD_CELL)**(2*len(rich)+31)
    taps = job.decoder(case)
    a,x = taps[1]
    b,y = taps[2]
    sites = tuple(sorted(set(a)^set(b)))
    extra = job.physical(case) + ((sites,x^y),)
    # Two distinct measured joint edges now give the same hard conflict.
    for obs, source, size, count in (
            (extra,job,3,5),
            (None,compile_independent_sets(nx.empty_graph(4),0,4),4,16)):
        if obs is None:
            obs = source.physical(case)
        live = scramble(obs,813917)
        new = MeasuredIndependentSetReference(reader,pins,live,weight=weight)
        old = EnumeratedFeatureReference(reader,pins,obs,weight=weight)
        assert new.model.size == size and old.floor == new.model.floor
        assert new.model.constant == source.ground_factor and new.model.constant*count == old.g
        m = new.model
        if size == 3:
            priced = [v for v,w in m.shore_factors(m.old) if len(v)==2 and len(w)==3]
            assert len(priced) == 3 and len(set(priced)) == len(m.graph.edges) == 2
        else:
            assert not m.graph.edges and all(new.hard_core.probability(15,v,Fraction(1,4096)) == (Fraction(1,2),)*2
                                             for v in m.graph)
        picked = new.draw(Random(503381), Fraction(1,2048))
        value, word = reader.native.complete(picked)
        assert literal_loss(case.native.printed,word,set(word)) == value
        assert all(word[v]==p for v,p in pins.items()) and all(sum(word[v] for v in s)%2==p for s,p in live)
        selected = read_vertices(source.decoder(case),word)
        assert not any(u in selected and v in selected for u,v in source.graph.edges)
        if size == 3:
            assert (1 in selected) == (2 in selected)
        print("layout, sources, simple edges, ground count, selected old vertices, physical loss",
              decorated,size,len(m.graph.edges),old.g,sorted(selected),value,flush=True)
    opposite = job.physical(case)+((sites,1^x^y),)
    try:
        MeasuredIndependentSetReference(reader,pins,scramble(opposite,813917),weight=weight)
    except ValueError as err:
        assert "incompatible occupation signs" in str(err)
    else:
        raise AssertionError("the plain unsigned conflict graph accepted opposite signs on merged leaves")
    oracle = EnumeratedFeatureReference(reader,pins,opposite,weight=weight)
    assert oracle.g == 4*job.ground_factor
    print("same support, opposite occupation constraints, exact surviving grounds",decorated,oracle.g,flush=True)


if __name__ == "__main__":
    all_small()
    for decorated in (False,True):
        named(decorated)
