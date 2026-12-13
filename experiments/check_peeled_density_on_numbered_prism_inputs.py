"""Same signed numbered streams, measured density 13/3 or four and both XOR offsets.

The physical test uses the reduced height-two and height-one markers.
The full-size fixed-index claim uses the eight- and seven-level counts.
"""
from fractions import Fraction as F
from random import Random
from sys import argv
import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedReference
from calibrated_seven_layer_prism_weights import interval_from_names, coin
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_one_edge_in_both_degree_six_prism_shores import logical_bins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import marker
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from peeling_the_exterior_at_the_fixed_prism_calibration import (
    NamedParityFiber,NumberedCyclicSAT,ParityReference,from_names,
)
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from tuning_the_connected_prism_front_at_one_fixed_back_length import (
    calibration, independent_set_print, physical_pins, triangle_rich_cubic, two_layers,
)


def direct(graph):
    bins = [0,0]
    for x in range(1<<len(graph)):
        if not any(x>>u & x>>v & 1 for u,v in graph.edges):
            bins[(x^(x>>1))&1] += 1
    return tuple(3*c for c in bins)


def front(d):
    fan,u = marker(1,1)
    outside = nx.complete_graph(6)
    outside.remove_edges_from((2*i,2*i+1) for i in range(d))
    g = nx.disjoint_union(fan,outside)
    g.add_edge(u,len(fan))
    return g


def physical(decorated):
    back = calibration(12,1)
    fronts = [front(2),front(3)]
    packets = [two_layers(g,back,services=19,sources=22) for g in fronts]
    rich,_ = triangle_rich_cubic(packets[0].prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=132571)
    pins = physical_pins(case,case.frame(0,Random(8147)))
    printed = case.native.printed
    reader = NumberedCyclicSAT(printed)
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    initial,pair = packets[0].physical(case)
    print("input",decorated,stream_digest(printed),len(printed),pair,len(initial),flush=True)
    prices,words = [],[]
    for k,packet in enumerate(packets):
        eq,held = packet.physical(case)
        assert held==pair and len(eq)==len(initial)==3479
        assert (eq==initial)==(k==0)
        assert packet.common==3 and len(eq[-1][0])==2
        direct_bins = {12:direct(fronts[k]),16:direct(back)}
        for offset in (0,1):
            obs = eq[:-1]+((eq[-1][0],eq[-1][1]^offset),)
            model = ParityReference(reader,pins,obs,weight=weight)
            tail = model.fiber.logical_count*model.law.q
            zero = NamedParityFiber(reader.native,model.ref,obs+((pair,0),))
            (_,mask,b), = set(zero.logical)-set(model.fiber.logical)
            bins = {}
            for sh,(marks,c,_) in zip(model.shores,model.inspect(pair),strict=True):
                g = sh.graph
                assert c==offset and len(marks)==2 and g.has_edge(*marks)
                assert nx.is_isomorphic(g,fronts[k] if len(g)==12 else back)
                assert sh.constant==packet.common
                rows = logical_bins(model.law,sh.old,model.fiber.logical,mask,b)
                expect = direct_bins[len(g)]
                assert rows==(expect[::-1] if offset else expect)
                bins[len(g)] = rows
            assert len(bins)==2
            observed = F(sum(v for u,v in bins.values()),sum(u+v for u,v in bins.values()))
            if not offset:
                prior,stats = interval_from_names(model,pins,pair,1,2)
                assert stats[:4]==(6,12,3,3) and prior[0]<=observed<=prior[1]
                assert coin(prior,tail,Random(6020)) is not None
            else:
                assert 1-prior[1]<=observed<=1-prior[0]
            if k==0:
                interval = from_names(model,pins,pair,1,2)
                assert interval[0]<=observed<=interval[1]
                sample = coin(interval,tail,Random(7385+offset))
                assert sample is not None
            else:
                try:
                    from_names(model,pins,pair,1,2)
                except ValueError as e:
                    assert "certified density" in str(e)
                else:
                    raise AssertionError("mean four should not certify")
                sample = None
            print("d,offset,bins,pair rate,proposed",2+k,offset,bins,observed,sample,flush=True)
            # Earlier sampler returns a full word on this small control.
            old = OpposedReference(reader,pins,obs,weight=weight)
            named = old.draw(Random(8105+2*k+offset),epsilon=F(1,64))
            assert model.law.energy(spins(old,named))==model.law.floor
            cost,word = reader.native.complete(named)
            assert all(word[v]==bit for v,bit in pins.items())
            assert all(word[u]^word[v]==bit for (u,v),bit in obs)
            assert literal_loss(printed,word,set(word))==cost
            a,b,c = MeasuredNativeRepair(reader,pins,obs).prices.prices(named).actual
            prices.append(repeats*(a+b)+c)
            words.append(word)
            print("prior pair,price",tuple(word[v] for v in pair),prices[-1],flush=True)
    for j in (0,2):
        p,n,clauses,costs = checked_repeated_words(
            reader.native,reader.fibers.pinned,repeats,words[j:j+2])
        assert list(costs)==prices[j:j+2] and clauses==p*(570,750)[decorated]
        print("literal replay",repeats,p,n,clauses,costs,flush=True)


if __name__=="__main__":
    for layout in argv[1:] or ("bare","decorated"):
        if layout not in ("bare","decorated"):
            raise ValueError(layout)
        physical(layout=="decorated")
