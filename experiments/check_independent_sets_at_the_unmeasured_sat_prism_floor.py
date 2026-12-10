"""Compare the conditional and original ground counts, thermal laws and complete numbered words."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_set_laws_on_jointly_measured_sat_prisms import independent_histograms, legal
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_received_binary_feature_words_on_a_planar_sat_prism import scrambled
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import read_vertices
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from local_measurement_ranks_on_numbered_cyclic_sat_sources import LocallyMeasuredReference
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms
from paired_spin_observations_at_the_original_sat_prism_floor import (
    OriginalFloorReference, compile_ground_spins, reject_unmeasured_spins,
)
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def genuine_triples():
    for (a,b),expected,coord in [((0,1),(793,1177,2201),(10,11)),((1,0),(794,806,838),(5,6))]:
        costs = local_prices(0,a,b)
        words = tuple(i for i,v in enumerate(costs) if v == min(costs))
        patterns = [tuple((w >> i)&1 for i in coord) for w in words]
        assert words == expected and set(patterns) == {(0,0),(0,1),(1,0)}
        assert all((w&1)==b and ((w >> 1)&1)==a for w in words)
        print("actual old endpoints, all unchanged minima, two observed sites and their digits",a,b,words,coord,patterns)


def density_controls():
    n = 5
    edges = list(combinations(range(n),2))
    for bits in range(1 << len(edges)):
        graph = nx.empty_graph(n)
        graph.add_edges_from(e for i,e in enumerate(edges) if bits >> i & 1)
        m,i = graph.number_of_edges(),len(list(nx.isolates(graph)))
        counts = [x for x in range(1 << n)
                  if all(not ((x>>u)&(x>>v)&1) for u,v in graph.edges())]
        d = 2*m-(n-i)
        density = Fraction(len(counts),2**i * 3**m)
        assert Fraction(1,3**d) <= density <= Fraction(2,3)**d
    print("finite repetition-excess bounds on original edge product",1 << len(edges))


def score_pair(reader, case, pins, obs, repeats, returned, repair):
    words, expected = [], []
    for name_word in returned:
        cost,w = reader.native.complete(name_word)
        assert literal_loss(case.native.printed,w,set(w)) == cost
        assert all(w[v] == bit for v,bit in pins.items())
        assert all(sum(w[v] for v in sites)%2 == bit for sites,bit in obs)
        a,b,c = repair.prices.prices(name_word).actual
        expected.append(repeats*(a+b)+c)
        words.append(w)
    p,_,rows,raw = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(raw) == expected
    return words,p,rows,raw


def received(decorated):
    graphs = [nx.star_graph(3),nx.path_graph(4)]
    jobs = [compile_ground_spins(g,2,6) for g in graphs]
    rich,_ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(64571)))
    repeats = 2*len(rich)+31
    w = grid_weight(COLD_CELL)**repeats
    for job,poly,alpha in zip(jobs,(129,65),(3,2),strict=True):
        evidence = job.physical(case)
        assert max(len(s) for s,_ in evidence) == 60
        assert max(Counter(v for s,_ in evidence for v in s).values()) <= 2
        observed = scrambled(evidence,92103) + (evidence[0],)
        model = OriginalFloorReference(reader,pins,observed,weight=w)
        assert model.floor == model.law.floor == -96 and model.g == job.ground_factor*poly
        assert model.law.g == 2*3**18
        assert Fraction(model.g, model.law.g) == Fraction(poly,2*3**11)
        assert model.fiber.lift_count == 1 << (29*len(rich))
        hists,width = independent_histograms(model.minima)
        total = Counter()
        for h in hists:
            total.update(h)
        assert len(hists)==16 and min(total)==model.floor and total[model.floor]==model.g
        assert sum(total.values())==model.fiber.logical_count
        prior,orig_width = sector_histograms(model.law,(0,)*model.law.N,0)
        assert min(prior[0])==model.floor and prior[0][model.floor]==model.law.g
        # Compare the entire two laws at a check temperature where the tail is readily measurable.
        mass = sum(c*Fraction(1,2)**(e-model.floor) for e,c in total.items())
        base = sum(c*Fraction(1,2)**(e-model.floor) for e,c in prior[0].items())
        assert 0 < mass/base < 1
        assert mass*model.law.g != base*model.g
        decoder = job.decoder(case)
        rng = Random(70193+decorated)
        samples = []
        for _ in range(12):
            named = model.draw(rng)
            physical = {abs(reader.native.mapping[v]): 1^((named>>j)&1)^int(reader.native.mapping[v]<0)
                        for j,v in enumerate(reader.native.sites)}
            assert all(physical[v]==b for v,b in pins.items())
            assert all(sum(physical[v] for v in s)%2==b for s,b in evidence+observed)
            xs = read_vertices(decoder,physical)
            assert legal(job.graph,xs)
            samples.append((xs,named))
        best,named = max(samples,key=lambda record:len(record[0]))
        assert len(best)==alpha
        repair = MeasuredNativeRepair(reader,pins,observed)
        assert repair.rank==0
        words,p,rows,raw = score_pair(reader,case,pins,evidence+observed,repeats,(named,repair.repair().word),repair)
        projected = [sorted(read_vertices(decoder,t)) for t in words]
        assert frozenset(projected[0])==best and 16*raw[1]<45*p
        # With no activity copies the same physical layout admits direct rejection at modest cost.
        plain = compile_ground_spins(job.graph,0,6)
        obs = plain.physical(case)
        exact = OriginalFloorReference(reader,pins,obs,weight=w)
        incumbent = LocallyMeasuredReference(reader,pins,obs,weight=w)
        assert (exact.floor,exact.g)==(incumbent.floor,incumbent.g)==(-96,plain.ground_factor*(9 if alpha==3 else 8))
        direct,trials = reject_unmeasured_spins(reader,pins,obs,Random(39017),weight=w)
        price,word = reader.native.complete(direct)
        assert literal_loss(case.native.printed,word,set(word))==price
        assert all(sum(word[v] for v in s)%2==b for s,b in obs)
        assert legal(job.graph,read_vertices(plain.decoder(case),word))
        print("layout, original graph, unchanged floor, conditional/original logical ground counts, rank/widths,"
              " measured and original levels, warm evidence probability, registered native P/rows/costs,"
              " decoded thermal/repair sets, first maximum in twelve, unboosted ground evidence and rejection trials",
              decorated,sorted(job.graph.edges()),model.floor,model.g,model.law.g,
              (len(model.fiber.logical),width,orig_width),(len(total),len(prior[0])),float(mass/base),
              p,rows,raw,projected,next(i+1 for i,(xs,_) in enumerate(samples) if len(xs)==alpha),
              Fraction(exact.g,exact.law.g),trials,flush=True)


if __name__ == "__main__":
    genuine_triples()
    density_controls()
    for decorated in (False,True):
        received(decorated)
