"""Keep both original SAT files, their spin frames and the two requested names fixed.
The observed matching changes. Small trees replace the registered seven-layer markers.
"""

from fractions import Fraction as F
from random import Random
import sys

import networkx as nx

from calibrated_seven_layer_prism_weights import calibrated_pair, coin, interval_from_names
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from check_one_edge_in_both_degree_six_prism_shores import logical_bins
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    calibration,calibration_count,forecast,rooted_graph,two_layers,
)
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print,triangle_rich_cubic


def sources():
    g = nx.star_graph(6)
    g.add_edge(3,4)
    yield g,1
    # A circular ladder on three rungs and its opposite closure.
    yield nx.circular_ladder_graph(3),0
    yield nx.complete_bipartite_graph(3,3),0


def brute(g, root):
    words = [t for t in range(1<<len(g))
             if all(not ((t>>v)&(t>>w)&1) for v,w in g.edges)]
    return len(words),sum(not (t>>root)&1 for t in words)


def check(decorated):
    jobs = [(g,v,k,two_layers(rooted_graph(g,v,1,k,1,1),calibration(12,1),side=12))
            for g,v in sources() for k in (0,1)]
    rich,_ = triangle_rich_cubic(jobs[0][-1].prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=16228+decorated)
    printed = case.native.printed
    pins = physical_pins(case,case.frame(0,Random(274)))
    weight = grid_weight(COLD_CELL)**(2*len(rich)+31)
    assert stream_digest(printed)==(
        "438658cac23c86e957cc4489d841a2310b2531f050866ae54e7f04a25d83a591",
        "2b11557d0dd0fbaef66d61bf0612aa9ccba2d061566c06f5486f622c04200f9b")[decorated]
    pair = ((925401,838931),(1133587,1152379))[decorated]
    eq,p = jobs[0][-1].physical(case)
    assert pair == p
    public = calibrated_pair(printed,pins,eq,pair,Random(770),weight=weight,degree=1,height=2)
    assert public[0] is not None
    reader = NumberedCyclicSAT(printed)
    print("layout",decorated,pair,len(printed),flush=True)
    for i,(g,v,k,job) in enumerate(jobs):
        rows,held = job.physical(case)
        assert held==pair
        model = ParityReference(reader,pins,rows,weight=weight)
        interval,stats = interval_from_names(model,pins,pair,degree=1,height=2)
        tail = model.law.q*model.fiber.logical_count
        draw = coin(interval,tail,Random(770+i))
        assert draw is not None
        if i==0:
            assert (draw,interval,stats)==public
        # Only now use producer roles for the check.
        assert stats[:4]==(1+len(g)+k,12,job.common,job.common)
        z,w = brute(g,v)
        expected = []
        for total,odd in ((forecast(1,z,w,k,1,1),forecast(1,z,w,k,1,1,odd=True)),
                          (calibration_count(12,1),calibration_count(12,1,odd=True))):
            expected.append(((total-odd)*job.common,odd*job.common))
        zero = NamedParityFiber(reader.native,model.ref,rows+((pair,0),))
        (_,mask,b), = set(zero.logical)-set(model.fiber.logical)
        actual = [logical_bins(model.law,s.old,model.fiber.logical,mask,b) for s in model.shores]
        assert sorted(actual)==sorted(expected)
        p = F(sum(o for _,o in actual),sum(e+o for e,o in actual))
        prior = model.probability(pair)
        lo,hi = interval
        assert lo<=p<=hi
        dyadic = F(int((lo+hi)*32768),65536)
        assert max(abs(p-prior),abs(p-dyadic))+tail < F(1,4)
        print("copies",k,"anchor",z,w,"pairs",len(rows),"stats",stats,"truth",p,
              "prior",prior,"coin",dyadic,"return",draw,flush=True)


if __name__=="__main__":
    for label in sys.argv[1:] or ("bare","decorated"):
        if label not in ("bare","decorated"):
            raise ValueError(label)
        check(label=="decorated")
