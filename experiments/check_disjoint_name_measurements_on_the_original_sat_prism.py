"""Check disjoint original names, both shore counts, full lifts and the unary/saturation boundaries."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_set_laws_on_jointly_measured_sat_prisms import legal
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from disjoint_name_pairs_at_the_original_planar_sat_floor import (
    OriginalUnaryReference, compile_disjoint_ports, prism_order, saturated_component_checks,
)
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import read_vertices
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from paired_spin_observations_at_the_original_sat_prism_floor import OriginalFloorReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def compile_controls():
    edges = list(combinations(range(5),2))
    for mask in range(1<<len(edges)):
        g = nx.empty_graph(5)
        g.add_edges_from(edge for i,edge in enumerate(edges) if (mask>>i)&1)
        job = compile_disjoint_ports(g)
        m,c,M = g.number_of_edges(),job.source_edges,job.prism.number_of_edges()
        assert len(job.checks) == 2+c-5+2*m and 3*len(job.checks)<=4*M
        assert job.ground_factor == 3**(M-c-m)*2**(c//2)
    for degree in range(1,36):
        job = compile_disjoint_ports(nx.star_graph(degree))
        assert len(job.taps)==degree+1 and 3*len(job.checks)<=4*job.prism.number_of_edges()
        assert prism_order(job.prism.edges())[1]<=4
    print("graph inventories checked",1<<len(edges),35,flush=True)


def original_bits(reader,word):
    return {abs(reader.native.mapping[v]):1^((word>>j)&1)^int(reader.native.mapping[v]<0)
            for j,v in enumerate(reader.native.sites)}


def check_component_rows(reader,ref,obs):
    rows = saturated_component_checks(reader.native,ref,obs)
    fiber = NamedParityFiber(reader.native,ref,obs)
    assert rows == tuple(sorted((mask,rhs) for _,mask,rhs in fiber.logical))
    assert len(obs)-len(rows) == len(fiber.lanes)
    return len(rows)


def decoded_multiplicities(reader,model,decoder):
    probes=[]
    for probe in decoder:
        fiber=NamedParityFiber(reader.native,model.ref,(probe,))
        (_,mask,rhs),=fiber.logical
        assert not fiber.lanes and mask.bit_count()==1
        edge,bit=divmod(mask.bit_length()-1-model.law.n,12)
        probes.append((edge,bit,rhs))
    result=Counter()
    for phase,old,ways in model.minima.grounds:
        selected=[]
        for i,(edge,bit,rhs) in enumerate(probes):
            u,v=model.law.ends[edge]
            state=2*((old>>u)&1)+((old>>v)&1)
            sector=model.minima.phases[phase][edge]
            words=model.minima.tables[edge][state][1][sector]
            values={((w>>bit)&1)^rhs for w in words}
            assert len(values)==1
            if values.pop():
                selected.append(i)
        result[tuple(selected)]+=ways
    return result


def unary_and_partial(reader,case,pins,weight,obs,ref,decorated):
    # Removing one true pair per saturated component makes every old spin word feasible.
    partial = tuple(pair for i,pair in enumerate(obs) if i%30)
    assert check_component_rows(reader,ref,partial)==0
    direct = OriginalUnaryReference(reader,pins,partial,weight=weight)
    assert direct.minima is None and direct.g == direct.law.g
    # Original single-name pins include an old endpoint, a three-fill port, and 29 free lanes.
    ground = direct.law.ground_word(Random(471))
    bits = original_bits(reader,direct.fiber.lift(ground,Random(14)))
    chosen = (0,direct.law.n+10,direct.law.n+12)
    blocks = [physical_spin_check(case,(site,),0)[0] for site in chosen]
    sites = blocks[0]+blocks[1]+blocks[2][1:]
    unary = tuple(((site,),bits[site]) for site in sites)
    single = OriginalUnaryReference(reader,pins,unary,weight=weight)
    assert len(single.fiber.logical)==2 and len(single.fiber.lanes)==87
    switch = ((blocks[0][0],),bits[blocks[0][0]]^1)
    expect_error(lambda: OriginalUnaryReference(reader,pins,unary+(switch,),weight=weight),"contradict")
    named = single.draw(Random(4952))
    price,word = reader.native.complete(named)
    assert all(word[v]==bits[v] for v in sites) and literal_loss(case.native.printed,word,set(word))==price
    flipped = tuple(((v,),bits[v]^(v==blocks[1][0])) for v in sites)
    other = OriginalUnaryReference(reader,pins,flipped,weight=weight)
    opposite = other.g if other.floor==other.law.floor else 0
    assert single.g+opposite==single.law.g//2
    # Both ends of a real old edge equal zero, excluding both old shores. Check the new floor independently.
    adjacent=[]
    for site in (0,1):
        names,rhs = physical_spin_check(case,(site,),0)
        adjacent.extend(((v,),rhs if i==0 else 0) for i,v in enumerate(names))
    raised=OriginalUnaryReference(reader,pins,adjacent,weight=weight)
    hist,width=sector_histograms(raised.law,raised.fiber.columns,len(raised.fiber.logical))
    h=hist[raised.fiber.target]
    assert raised.floor==min(h)>raised.law.floor and raised.g==h[raised.floor] and width==raised.minima.width==4
    price2,full=reader.native.complete(raised.draw(Random(138)))
    assert all(full[v]==b for (v,),b in adjacent) and literal_loss(case.native.printed,full,set(full))==price2
    # Self-pairs, parallel pairs, mixed components, and a swallowed native gauge.
    rng=Random(9078)
    base=[physical_spin_check(case,(i,),0)[0] for i in range(6)]
    for j in range(45):
        names=list(sum(base[:1+j%6],()))
        rng.shuffle(names)
        varied=tuple(((a,b),rng.randrange(2)) for a,b in zip(names[::2],names[1::2],strict=True))
        full=check_component_rows(reader,ref,varied)
        assert full>=1 and check_component_rows(reader,ref,varied[1:])==full-1
    print("layout, weakened matching rank, 89 unary pins, two ground counts at opposite second spin,"
          " 45 signed matchings and partial controls, base native price",
          decorated,len(direct.fiber.logical),single.g,opposite,price,
          "ground-excluding 60 unary pins, true floor/count, strip width and original price",
          raised.floor,raised.g,width,price2,flush=True)


def received(decorated):
    jobs = [compile_disjoint_ports(g,6) for g in (nx.star_graph(3),nx.path_graph(4))]
    rich,_ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(64571)))
    R = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**R
    for j,(job,number) in enumerate(zip(jobs,(9,8),strict=True)):
        obs = job.physical(case)
        assert len(obs)==360 and len({v for s,_ in obs for v in s})==720
        model = OriginalFloorReference(reader,pins,obs,weight=weight)
        assert model.floor == model.law.floor == -96
        assert model.g == job.ground_factor*number == (314928,279936)[j]
        assert model.law.g == 2*3**18 and check_component_rows(reader,model.ref,obs)==12
        assert model.fiber.lift_count == 1 << (29*(len(rich)-12))
        assert len(model.fiber.lanes)==348
        decoder = job.decoder(case)
        masses=decoded_multiplicities(reader,model,decoder)
        accepted={tuple(v for v in job.graph if mask>>v&1) for mask in range(1<<len(job.graph))
                  if all(not (mask>>u & mask>>v & 1) for u,v in job.graph.edges())}
        assert set(masses)==accepted and set(masses.values())=={job.ground_factor}
        rng = Random(30214+decorated)
        samples=[]
        for _ in range(32):
            named=model.draw(rng)
            physical=original_bits(reader,named)
            assert all(physical[a]^physical[b]==rhs for (a,b),rhs in obs)
            xs=read_vertices(decoder,physical)
            assert legal(job.graph,xs)
            samples.append((xs,named))
        best,named=max(samples,key=lambda pair:len(pair[0]))
        assert len(best)==(3,2)[j]
        repair=MeasuredNativeRepair(reader,pins,obs)
        assert repair.rank==348
        fixed=repair.repair(named)
        words,P,rows,scores=score_pair(reader,case,pins,obs,R,(named,fixed.word),repair)
        assert 16*scores[1]<45*P and read_vertices(decoder,words[1])==best
        print("layout, graph, floor, measured/original logical counts, physical lift exponent, spin evidence,"
              " physical evidence = spin evidence times 2^-348, decoded set, registered P/rows and scores",
              decorated,sorted(job.graph.edges()),model.floor,model.g,model.law.g,
              model.fiber.lift_count.bit_length()-1,Fraction(model.g,model.law.g),sorted(best),P,rows,scores,flush=True)
        if j==0:
            unary_and_partial(reader,case,pins,weight,obs,model.ref,decorated)


if __name__ == "__main__":
    compile_controls()
    for decorated in (False,True):
        received(decorated)
