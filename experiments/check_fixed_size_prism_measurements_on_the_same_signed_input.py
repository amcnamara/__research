"""Same signed clauses and requested names. Only the disjoint observations may change.
Use a six-vertex marker in this finite test. The seven-layer margin is checked separately.
"""

from fractions import Fraction as F
from random import Random
import sys

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedReference
from calibrated_seven_layer_prism_weights import coin, interval_from_names
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_one_edge_in_both_degree_six_prism_shores import logical_bins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import calibration_count, counts
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from tuning_the_connected_prism_front_at_one_fixed_back_length import (
    append_tiles, calibration, independent_set_print, physical_pins, rooted_graph, tile_mass,
    triangle_rich_cubic, two_layers,
)


def physical(decorated):
    core = rooted_graph(nx.empty_graph(1),0,1,0,1,1)
    fronts = [append_tiles(core,6,1,h) for h in range(2)]
    back = calibration(len(fronts[0]),1)
    packets = [two_layers(g,back,sources=22,services=17) for g in fronts]
    rich,_ = triangle_rich_cubic(packets[0].prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=17398)
    pins = physical_pins(case,case.frame(0,Random(2967)))
    printed = case.native.printed
    reader = NumberedCyclicSAT(printed)
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    equations,pair = packets[0].physical(case)
    print("input", decorated, stream_digest(printed), pair, len(printed), len(equations), flush=True)
    prices,words = [],[]
    for h,packet in enumerate(packets):
        eq,held = packet.physical(case)
        assert held==pair and len(eq)==len(equations)==3119
        assert (eq==equations) == (h==0)
        model = ParityReference(reader,pins,eq,weight=weight)
        interval,stats = interval_from_names(model,pins,pair,degree=1,height=2)
        assert stats[:4] == (8,14,27,27)
        zero = NamedParityFiber(reader.native,model.ref,eq+((pair,0),))
        (_,mask,b), = set(zero.logical)-set(model.fiber.logical)
        tail = model.law.q*model.fiber.logical_count
        bins = {}
        for shore,(marks,c,_) in zip(model.shores,model.inspect(pair),strict=True):
            g = shore.graph
            n = len(g)
            assert c == 0 and len(marks)==2 and g.has_edge(*marks)
            assert n in (14,18) and nx.is_isomorphic(g,fronts[h] if n==14 else back)
            assert nx.is_bipartite(g) and nx.is_connected(g) and max(dict(g.degree).values())<=6
            assert shore.constant == packet.common == 27
            first,second = logical_bins(model.law,shore.old,model.fiber.logical,mask,b)
            def amount(index):
                if n==18:
                    return calibration_count(14,1,odd=index)
                return tile_mass(1,h,(2*counts(1,1)[index],counts(1,1,True)[index]))
            assert (first+second,second) == (27*amount(0),27*amount(1))
            bins[n] = first,second
        observed = F(sum(b for a,b in bins.values()),sum(a+b for a,b in bins.values()))
        prior = model.probability(pair)
        returned = coin(interval,tail,Random(781+h))
        assert returned is not None and interval[0] <= observed <= interval[1]
        assert abs(prior-observed)+tail < F(1,4)
        print("switch", h, "j", len(fronts[h]), "bins", bins, "truth", observed,
              "earlier", prior, "pressure coin", returned,flush=True)
        direct = OpposedReference(reader,pins,eq,weight=weight)
        named = direct.draw(Random(42681+h),epsilon=F(1,64))
        assert model.law.energy(spins(direct,named)) == model.law.floor
        cost,word = reader.native.complete(named)
        assert all(word[v]==bit for v,bit in pins.items())
        assert all(word[u]^word[v]==bit for (u,v),bit in eq)
        assert literal_loss(printed,word,set(word)) == cost
        a,b,c = MeasuredNativeRepair(reader,pins,eq).prices.prices(named).actual
        prices.append(repeats*(a+b)+c)
        words.append(word)
        print("original pair", tuple(word[v] for v in pair), "price", prices[-1],flush=True)
    p,n,clauses,costs = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(costs)==prices and clauses==p*(570,750)[decorated]
    print("literal replay", repeats,p,n,clauses,costs,flush=True)


if __name__=="__main__":
    for layout in sys.argv[1:] or ("bare","decorated"):
        if layout not in ("bare","decorated"):
            raise ValueError(layout)
        physical(layout=="decorated")
