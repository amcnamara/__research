"""Read one vs two replica vacancies from identical signed clauses and compare charged physical majorities."""

from fractions import Fraction
from math import comb
from random import Random
from types import SimpleNamespace
import sys

import networkx as nx

from a_bounded_vacancy_census_on_degree_six_measured_prisms import (
    pack_census, partition_from_census, physical_majority, replica_xor_coin, vacancy_from_threshold_means,
)
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import scramble, stream_digest
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import compile_independent_sets, read_vertices
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from reading_independent_set_laws_from_numbered_prism_measurements import PrismConflictLaw, UnitHardCore
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from shared_response_polynomials import independent_sets


def exact_rates():
    a,b = Fraction(64,65),Fraction(33,65)
    one = Fraction(193,260)
    assert abs(a-one) < Fraction(1,4) and abs(b-one) < Fraction(1,4)
    assert a*a - b*b == Fraction(3007,4225) and a*a-Fraction(1,4) > Fraction(5,8) > b*b+Fraction(1,4)
    assert replica_xor_coin(1) == one
    xor_pair = tuple(2*p*(1-p) for p in (a,b))
    assert xor_pair == (Fraction(128,4225),Fraction(2112,4225))
    assert all(abs(x-replica_xor_coin(2))+Fraction(1,10000) < Fraction(1,4) for x in xor_pair)
    print("two stars, single vacancy probabilities, shared one-coin rate, both-vacant probabilities",
          a,b,one,a*a,b*b,flush=True)
    print("same two unknown parities under XOR",xor_pair,"single common coin",replica_xor_coin(2),flush=True)


def binomial_thresholds(p,k):
    mass = [comb(k,i) * p**i * (1-p)**(k-i) for i in range(k+1)]
    tails = [Fraction(0)]*k
    total = Fraction(0)
    for j in range(k,0,-1):
        total += mass[j]
        tails[j-1] = total
    return tails


def perturbed_means():
    # Synthetic scalar replies need not arise from one coherent distribution on the k counts.
    k=64
    tested, largest, reversals = 0, Fraction(0), 0
    for graph in nx.graph_atlas_g():
        if not 1 <= len(graph) <= 5:
            continue
        edges = [(1<<u)|(1<<v) for u,v in graph.edges]
        sets = independent_sets(len(graph),edges)
        for v in graph:
            p = Fraction(sum(not ((s>>v)&1) for s in sets),len(sets))
            tails=binomial_thresholds(p,k)
            for mode in (0,1,2):
                noisy = [min(Fraction(1),max(Fraction(0),x+(
                    Fraction(5,16) if mode==1 or (mode==2 and j%3) else -Fraction(5,16))))
                         for j,x in enumerate(tails)]
                reversals += int(any(a<b for a,b in zip(noisy,noisy[1:])))
                error = abs(vacancy_from_threshold_means(noisy)-p)
                assert error <= Fraction(3,16)+Fraction(1,k)
                largest=max(largest,error)
                tested+=1
    assert reversals
    print("perturbed threshold vectors, nonmonotone responses, maximal observed error",
          tested,reversals,largest,flush=True)
    # Exercise the full deletion and aggregation code with an exact probability tape on tiny graphs.
    # Original raw callbacks are tested separately below; this simulated oracle supplies just one bit.
    graph=nx.path_graph(3)
    calls=0
    def prepare(g,v,copies):
        nonlocal calls
        calls+=1
        vertices=list(g)
        pos={w:i for i,w in enumerate(vertices)}
        sets=independent_sets(len(g),[(1<<pos[x])|(1<<pos[y]) for x,y in g.edges])
        p=Fraction(sum(not ((s>>pos[v])&1) for s in sets),len(sets))
        return SimpleNamespace(printed=binomial_thresholds(p,copies),pins=None,observations=None,taps=lambda j:j)
    rng=Random(281147)
    reads=0
    def scalar(probabilities,_pins,_observations,argument):
        nonlocal reads
        reads+=1
        p=probabilities[argument-1]
        return int(rng.randrange(p.denominator) < p.numerator)
    est=partition_from_census(graph,8,Fraction(1,32),prepare,scalar)
    assert calls==3 and 3 < est < 8 and reads==3*8*128*(2*3*8*32+1).bit_length()
    print("simulated all-vacant chain, exact 5, estimate, input frames and scalar bits",est,calls,reads,flush=True)


def read_tap(reader,ref,model,tap):
    probe = NamedParityFiber(reader.native,ref,(tap,))
    assert not probe.lanes and len(probe.logical) == 1
    _,mask,rhs = probe.logical[0]
    for j,(marker,ids) in enumerate(model.blocks):
        for bit,f in enumerate(ids):
            support = sum(1 << (ref.spins.n+12*j+s) for s,tag in enumerate(marker) if tag == 1 << bit)
            if support == mask:
                group,offset = model.group_of[f]
                assert group is not None
                return group, offset^rhs^model.occupied[group]^1
    raise AssertionError("a physical query failed to recover its measured feature")


def original(decorated):
    source = nx.disjoint_union(nx.star_graph(6),nx.star_graph(6))
    job = compile_independent_sets(source,0)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=911123+int(decorated))
    pins = physical_pins(case,case.frame(0,Random(381915)))
    reader = NumberedFewFieldSAT(case.native.printed)
    power = 2*len(rich)+31
    ref = reader.condition(reader.read_pins(pins), grid_weight(COLD_CELL)**power)
    obs = scramble(job.physical(case),345879)
    fiber = NamedParityFiber(reader.native,ref,obs)
    model = PrismConflictLaw(ref.spins,fiber.columns,fiber.target)
    try:
        UnitHardCore(model.graph,model.activity)
    except ValueError as error:
        assert "degree-five" in str(error)
    else:
        raise AssertionError("the degree-five promise accepted two degree-six vertices")
    assert nx.is_isomorphic(source,model.graph) and model.constant == job.ground_factor
    sets = independent_sets(model.size,[(1<<u)|(1<<v) for u,v in model.graph.edges])
    assert len(sets) == 65**2 and all(x==1 for x in model.activity)
    assert fiber.logical_count*ref.spins.q < Fraction(1,10000)
    programs, projections = [], []
    for marks,degree in (((0,7),6),((1,8),1)):
        program = pack_census(job,case,pins,marks)
        program.observations = obs
        probes = [read_tap(reader,ref,model,tap) for tap in program.vacancies]
        assert all(model.graph.degree[v] == degree and flip == 1 for v,flip in probes)
        numerators=[]
        for boundary in (1,2):
            taps = program.taps(boundary)
            assert len(set(v for sites,_ in taps for v in sites)) == 180
            votes = [sum(((x>>v)&1)^flip for v,flip in probes) >= boundary for x in sets]
            numerators.append(sum(votes))
        expected = (4224,4096) if degree==6 else (3201,1089)
        assert tuple(numerators) == expected
        xor = sum(sum(((x>>v)&1)^flip for v,flip in probes)%2 for x in sets)
        assert xor == (128 if degree == 6 else 2112)
        programs.append(program)
        projections.append(probes)
    # Produce complete contrasting support words. Also read a genuine uniform ground sample and the prior repair.
    rng = Random(973731)
    repair = MeasuredNativeRepair(reader,pins,obs).repair().word
    cases = []
    for desired in ((1,0),(0,1)):
        x = next(x for x in sets if tuple(int(all(((x>>v)&1)^f for v,f in probe)) for probe in projections)==desired)
        cases.append((fiber.lift(model.fill({v for v in model.graph if (x>>v)&1},rng),rng),desired))
    x = rng.choice(sets)
    sampled = fiber.lift(model.fill({v for v in model.graph if (x>>v)&1},rng),rng)
    cases.extend(((sampled,None),(repair,None)))
    results=[]
    for named,desired in cases:
        cost,word=reader.native.complete(named)
        assert literal_loss(case.native.printed,word,set(word)) == cost
        assert all(word[v]==b for v,b in pins.items()) and all(sum(word[v] for v in s)%2==b for s,b in obs)
        xs = read_vertices(job.decoder(case),word)
        bits=tuple(physical_majority(program.taps(2),word) for program in programs)
        assert bits==(int(0 not in xs and 7 not in xs),int(1 not in xs and 8 not in xs))
        if desired is not None:
            assert bits==desired
        results.append((cost,bits,not any(u in xs and v in xs for u,v in source.edges)))
    print("layout, raw rows/hash, measured logical groups, occupied/vacant census denominator,",
          "original costs/center bit/leaf bit/legal for two supports, uniform draw and repair",
          decorated,len(case.native.printed),stream_digest(case.native.printed),model.size,len(sets),results,
          "registered exponent, named bits/argument",power,180,flush=True)


if __name__=="__main__":
    exact_rates()
    for name in sys.argv[1:] or ("numerical","bare","decorated"):
        if name=="numerical":
            perturbed_means()
        if name in ("bare","decorated"):
            original(name=="decorated")
