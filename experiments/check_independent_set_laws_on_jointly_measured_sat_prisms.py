"""Check every feature sector, both original layouts and independent sets decoded from named Gibbs returns."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from random import Random

import networkx as nx

from binary_features_in_the_measured_planar_sat_reference import BinaryFeatureReference
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import (
    EnumeratedFeatureReference, compile_independent_sets, read_vertices,
)
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from local_measurement_ranks_on_numbered_cyclic_sat_sources import LocallyMeasuredReference
from marked_energy_histograms_on_buffered_sat_spins import sum_factors
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


@cache
def packed_local(uv, marker, sector, bits):
    counts = Counter()
    for word, e in enumerate(local_prices(0, uv//2, uv%2)):
        value = 0
        for i,c in enumerate(marker):
            if word >> i & 1:
                value ^= c
        if value == sector:
            counts[12+e] += 1
    return sum(count << (bits*shifted) for shifted,count in counts.items())


def independent_histograms(model):
    """Use the prior width-four sum-product on original edge factors at each inferred feature word."""
    law = model.law
    graph = nx.Graph()
    graph.add_edges_from(law.ends)
    order,width = fill_order(graph)
    bits = law.N+1
    mask = (1 << bits)-1
    results = []
    for phase in model.phases:
        factors = [((i,),{(0,):1 << bits,(1,):1}) for i in range(law.n)]
        for uv,(marker,_),sector in zip(law.ends,model.blocks,phase,strict=True):
            table = {(a,b):packed_local(2*a+b,marker,sector,bits) for a,b in product((0,1), repeat=2)}
            factors.append((uv,table))
        value = sum_factors(factors,order)
        hist = {}
        energy = -law.N
        while value:
            count = value & mask
            if count:
                hist[energy] = count
            value >>= bits
            energy += 1
        results.append(hist)
    return results,width


def recovered_readouts(reader, conditional, decoder):
    model = conditional.minima
    result = []
    for probe in decoder:
        fiber = NamedParityFiber(reader.native, conditional.ref, (probe,))
        (_,mask,offset), = fiber.logical
        assert not fiber.lanes and mask.bit_count() == 2
        site = (mask & -mask).bit_length()-1-model.law.n
        edge,position = divmod(site,12)
        bit = model.blocks[edge][0][position]
        assert bit.bit_count() == 1
        expected = sum(1 << (model.law.n+12*edge+i) for i,c in enumerate(model.blocks[edge][0]) if c == bit)
        assert mask == expected
        result.append((edge,bit,offset))
    return result


def legal(graph,selected):
    return all(u not in selected or v not in selected for u,v in graph.edges())


def received(decorated):
    graphs = [nx.star_graph(3), nx.path_graph(4)]
    jobs = [compile_independent_sets(g,2,6) for g in graphs]
    rich,_ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    pins = physical_pins(case,case.frame(0,Random(64571)))
    reader = NumberedCyclicSAT(case.native.printed)
    repeats = 2*len(rich)+31
    w = grid_weight(COLD_CELL)**repeats
    for job,poly,alpha in zip(jobs,(129,65),(3,2),strict=True):
        obs = job.physical(case)
        assert max(len(s) for s,_ in obs) == 120
        assert max(Counter(v for s,_ in obs for v in s).values()) <= 2
        expect_error(lambda: BinaryFeatureReference(reader,pins,obs,weight=w), "unsupported measurements")
        model = EnumeratedFeatureReference(reader,pins,obs,weight=w)
        oracle = model.minima
        assert model.floor == -92 and model.g == job.ground_factor*poly
        assert model.fiber.lift_count == 1 << (29*len(rich))
        counts = oracle.measure()[model.fiber.target]
        assert len({old for _,old,_ in oracle.grounds}) == 1
        decoder = job.decoder(case)
        projected = recovered_readouts(reader,model,decoder)
        histograms,width = independent_histograms(oracle)
        by_size = Counter()
        levels = Counter()
        seen = set()
        for phase,hist in zip(oracle.phases,histograms,strict=True):
            xs = frozenset(i for i,(edge,bit,offset) in enumerate(projected) if bool(phase[edge]&bit)^offset)
            assert xs not in seen
            seen.add(xs)
            expected = job.ground_factor * 4**len(xs) if legal(job.graph,xs) else 0
            assert hist.get(model.floor,0) == expected
            assert min(hist) == model.floor + int(not legal(job.graph,xs))
            if expected:
                by_size[len(xs)] += expected
            levels.update(hist)
        assert (min(levels),levels[min(levels)]) == counts
        assert len(seen) == 16 and sum(levels.values()) == model.fiber.logical_count
        assert max(by_size) == alpha
        # Upper-bound the entire nonground tail with its real number of logical assignments.
        tail = model.fiber.logical_count * model.law.q / model.g
        assert tail < Fraction(1,2**100)
        native = MeasuredNativeRepair(reader,pins,obs)
        assert native.rank == 0
        repair = native.repair().word
        solutions = []
        rng = Random(171712+decorated)
        for _ in range(8):
            named = model.draw(rng)
            # The original Boolean decoder only reads its designated exterior names.
            addresses = {abs(reader.native.mapping[v]): 1^((named>>j)&1)^int(reader.native.mapping[v]<0)
                         for j,v in enumerate(reader.native.sites)}
            assert all(addresses[v] == bit for v,bit in pins.items())
            assert all(sum(addresses[v] for v in sites)%2 == bit for sites,bit in obs)
            xs = read_vertices(decoder,addresses)
            assert legal(job.graph,xs)
            solutions.append((xs,named))
        best,thermal = max(solutions,key=lambda record:len(record[0]))
        assert len(best) == alpha
        words,prices,outputs = [],[],[]
        for x in (thermal,repair):
            cost,word = reader.native.complete(x)
            assert literal_loss(case.native.printed,word,set(word)) == cost
            assert all(word[v] == bit for v,bit in pins.items())
            assert all(sum(word[v] for v in sites)%2 == bit for sites,bit in obs)
            outputs.append(sorted(read_vertices(decoder,word)))
            words.append(word)
            a,b,c = native.prices.prices(x).actual
            prices.append(repeats*(a+b)+c)
        p,_,rows,raw = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
        assert frozenset(outputs[0]) == best and raw == tuple(prices) and 16*raw[1] < 45*p
        print("layout, independent-set graph, alpha, residual logical rank, phase fibers, histogram levels/width,"
              " original floor/count, ground weights by size, eight sampled sizes, two decoded sets,"
              " true registered P/clauses/scores",decorated,sorted(job.graph.edges()),alpha,len(model.fiber.logical),
              len(seen),len(levels),width,model.floor,model.g,
              [by_size[i]//job.ground_factor for i in range(alpha+1)],
              [len(xs) for xs,_ in solutions],outputs,p,rows,raw,flush=True)

    # On the identical original stream a single input arc is a cheap earlier-solver control.
    small = compile_independent_sets(nx.path_graph(2),0,6)
    evidence = small.physical(case)
    old = LocallyMeasuredReference(reader,pins,evidence,weight=w)
    new = EnumeratedFeatureReference(reader,pins,evidence,weight=w)
    assert (old.floor,old.g) == (new.floor,new.g) == (old.law.floor+2,3*small.ground_factor)
    print("same-input earlier measured join, layout, local rank, floor and true count",
          decorated,max(old.minima.local_ranks),new.floor,new.g,flush=True)


if __name__ == "__main__":
    for decorated in (False,True):
        received(decorated)
