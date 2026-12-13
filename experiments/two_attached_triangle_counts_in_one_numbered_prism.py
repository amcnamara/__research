"""Two attached triangle copies, with or without the extra leaves, on identical signed bytes."""

from fractions import Fraction as F
from random import Random
import sys

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedReference
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_one_edge_in_both_degree_six_prism_shores import logical_bins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    calibration, calibration_count, forecast, invert, rooted_graph, two_layers,
)
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from seven_or_eight_matched_layers_at_a_prism_edge import common_probability, draw_eight


def physical(decorated):
    back=calibration(13,1)
    front=[rooted_graph(nx.cycle_graph(3),0,2,k,1,1) for k in (0,1)]
    jobs=[two_layers(f,back,side=12) for f in front]
    rich,_=triangle_rich_cubic(jobs[0].prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=16228+decorated)
    printed=case.native.printed
    pins=physical_pins(case,case.frame(0,Random(274)))
    digest=stream_digest(printed)
    assert digest==("438658cac23c86e957cc4489d841a2310b2531f050866ae54e7f04a25d83a591",
                    "2b11557d0dd0fbaef66d61bf0612aa9ccba2d061566c06f5486f622c04200f9b")[decorated]
    print("physical",decorated,digest,flush=True)
    reader=NumberedCyclicSAT(printed)
    repeats=2*len(rich)+31
    weight=grid_weight(COLD_CELL)**repeats
    masses=[]
    fixed=None
    words=[]
    prices=[]
    for k,job in enumerate(jobs):
        eq,pair=job.physical(case)
        if fixed is None:
            fixed=pair
        assert fixed==pair and pins.keys().isdisjoint(pair)
        model=ParityReference(reader,pins,eq,weight=weight)
        ref=model.ref
        law=model.law
        data=model.inspect(pair)
        assert len(data)==2
        new=NamedParityFiber(reader.native,ref,eq+((pair,0),))
        (_,mask,rhs),=set(new.logical)-set(model.fiber.logical)
        actual=[]
        for s,(marks,c,interval) in zip(model.shores,data,strict=True):
            assert nx.is_connected(s.graph) and len(marks)==2 and not c
            halo=set(marks).union(*(s.graph[v] for v in marks))
            assert nx.is_isomorphic(s.graph.subgraph(halo),nx.path_graph(4))
            left=len(s.graph)!=len(back)
            assert nx.is_isomorphic(s.graph,front[k] if left else back)
            bins=logical_bins(law,s.old,model.fiber.logical,mask,rhs)
            total=sum(bins)
            values=[forecast(2,4,3,k,1,1,odd=b) if left else calibration_count(13,1,odd=b) for b in (0,1)]
            assert (total,bins[1])==tuple(job.common*t for t in values)
            assert s.constant==job.common
            if left:
                masses.append(total//s.constant)
            actual.append(bins)
        p=F(sum(y for x,y in actual),sum(x+y for x,y in actual))
        print("two occupied shores",k,"pair",pair,"observations",len(eq),"scalar",job.common,
              "bins",actual,"mixture",p,"common forecast",model.probability(pair),flush=True)
        direct=OpposedReference(reader,pins,eq,weight=weight)
        named=direct.draw(Random(58523+k),epsilon=F(1,64))
        assert law.energy(spins(direct,named))==law.floor
        cost,word=reader.native.complete(named)
        assert all(word[x]==b for x,b in pins.items())
        assert all(word[u]^word[v]==b for (u,v),b in eq)
        assert literal_loss(printed,word,set(word))==cost
        a,b,c=MeasuredNativeRepair(reader,pins,eq).prices.prices(named).actual
        prices.append(repeats*(a+b)+c)
        words.append(word)
        print("returned pair",tuple(word[x] for x in pair),flush=True)
    assert masses==[744,2160]
    assert invert(3,2,*masses,1,1)==(F(3,4),F(4))
    print("restored ratio and count",masses,invert(3,2,*masses,1,1),flush=True)
    # Shared neighbor, diamond and a common path. The only extra vertex is at distance nine.
    first=nx.Graph([(0,1),(0,2),(1,2),(2,3),(2,4),(3,5),(4,5)]+[(v,v+1) for v in range(5,10)])
    second=first.copy()
    second.add_edge(10,11)
    equal=two_layers(first,second,side=12)
    eq,pair=equal.physical(case)
    assert pair==fixed
    model=ParityReference(reader,pins,eq,weight=weight)
    predicted=common_probability(model,pair)
    returned=draw_eight(model,pins,pair,Random(271+decorated))
    appended=NamedParityFiber(reader.native,model.ref,eq+((pair,0),))
    (_,mask,rhs),=set(appended.logical)-set(model.fiber.logical)
    bins=[logical_bins(model.law,s.old,model.fiber.logical,mask,rhs) for s in model.shores]
    assert sorted(len(s.graph) for s in model.shores)==[11,12]
    actual=F(sum(y for x,y in bins),sum(x+y for x,y in bins))
    assert len(eq)==2099 and actual==F(157,263) and predicted==F(7703305,12905737)
    assert sorted(bins)==[(4782969,7085880),(7735419,11455506)]
    assert abs(actual-predicted)+F(1,65536)+model.fiber.logical_count*model.law.q < F(1,4)
    print("eight-layer match",pair,len(eq),bins,actual,predicted,returned,flush=True)
    P,n,clauses,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(costs)==prices
    assert (repeats,P,n,clauses)==(943,1506396,(453479917,589055557)[decorated],P*(570,750)[decorated])
    assert costs==((4210646,4323806),(4136046,4154906))[decorated]
    print("native",decorated,repeats,P,n,clauses,costs,flush=True)


if __name__=="__main__":
    for label in sys.argv[1:] or ("bare","decorated"):
        if label not in ("bare","decorated"):
            raise ValueError(label)
        physical(label=="decorated")
