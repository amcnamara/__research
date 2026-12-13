"""Test the two extremal marked edges on exactly the same pinned native layouts."""

from fractions import Fraction as F
from itertools import product
from random import Random
import sys

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import OpposedReference
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from one_edge_in_both_degree_six_prism_shores import (
    HIGH, LOW, MID, RADIUS, draw_pair, endpoint_type, low_marker, radius_forecast, two_layers,
)
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def fixtures():
    front=[nx.disjoint_union_all([nx.path_graph(2)]*9+[nx.empty_graph(1)]),
           nx.disjoint_union(nx.path_graph(2),nx.complete_graph(5))]
    other=nx.disjoint_union(low_marker(),nx.empty_graph(1))
    return [two_layers(g,other) for g in front]


def logical_bins(law,old,rows,mask,rhs):
    """Contract the received parity by pinning one active interior at a time."""
    rhs^=(old&mask).bit_count()%2
    masks=[]
    for j in range(len(law.ends)):
        m=mask & (4095 << (law.n+12*j))
        if m:
            masks.append(m)
    assert 0<len(masks)<=4
    masses=[0,0]
    for values in product((0,1),repeat=len(masks)):
        checks=rows+tuple((None,u,b) for u,b in zip(masks,values,strict=True))
        masses[rhs^(sum(values)%2)]+=ThreeFillShore(law,old,checks).count
    return tuple(masses)


def physical(decorated):
    from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
    from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
    from check_registered_cyclic_planar_sat_words import checked_repeated_words
    from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
    from repairing_measured_named_planar_sat_words import MeasuredNativeRepair

    jobs=fixtures()
    rich,_=triangle_rich_cubic(jobs[0].prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=16121+decorated)
    pins=physical_pins(case,case.frame(0,Random(7731)))
    printed=case.native.printed
    digest=stream_digest(printed)
    assert digest==("724e2b28f2031d7afbc680b2e588805b96f8d50100ce7932a3bd2134167e221e",
                    "990c927326c2a30708f3f29f67b1ffa58c38dc606cfe177a0c74a65626daa8ae")[decorated]
    print("signed stream",decorated,digest,flush=True)
    reader=NumberedCyclicSAT(printed)
    repeats=2*len(rich)+31
    weight=grid_weight(COLD_CELL)**repeats
    words=[]
    prices=[]
    rates=[]
    fixed=None
    for i,job in enumerate(jobs):
        equations,pair=job.physical(case)
        if fixed is None:
            fixed=pair
        assert pair==fixed and not set(pair).intersection(pins)
        model=ParityReference(reader,pins,equations,weight=weight)
        assert radius_forecast(model,pair)==MID
        print("radius draw",draw_pair(model,pins,pair,Random(7731+i)),flush=True)
        records=model.inspect(pair)
        try:
            model.probability(pair)
        except ValueError as exc:
            assert "common quarter" in str(exc)
        else:
            raise AssertionError("edge hull falsely claimed the quarter")
        law=model.law
        for v in pair:
            one=NamedParityFiber(reader.native,model.ref,equations+(((v,),0),))
            assert one.logical==model.fiber.logical and one.lift_count*2==model.fiber.lift_count
        refined=NamedParityFiber(reader.native,model.ref,equations+((pair,0),))
        (_,mask,rhs),=set(refined.logical)-set(model.fiber.logical)
        assert refined.lift_count==model.fiber.lift_count
        masses={}
        for shore,(marks,b,interval) in zip(model.shores,records,strict=True):
            p=endpoint_type(shore.graph,marks)
            assert b==0 and interval==(p,p)
            masses[p]=logical_bins(law,shore.old,model.fiber.logical,mask,rhs)
            assert F(masses[p][1],sum(masses[p]))==p
            print("shore",len(shore.graph),shore.constant,marks,b,p,masses[p],flush=True)
        assert masses=={HIGH:((13122,26244),(6,12))[i],LOW:(2048,128)}
        rate=F(sum(y for x,y in masses.values()),sum(x+y for x,y in masses.values()))
        rates.append(rate)
        print("plate",decorated,i,"pair",pair,"observations",len(equations),"free",
              model.fiber.lift_count.bit_length()-1,"N",law.N,"rate",rate,flush=True)
        assert abs(rate-MID)+model.fiber.logical_count*law.q < RADIUS
        incumbent=OpposedReference(reader,pins,equations,weight=weight)
        named=incumbent.draw(Random(4508+i),epsilon=F(1,64))
        assert law.energy(spins(incumbent,named))==law.floor
        price,word=reader.native.complete(named)
        assert all(word[v]==b for v,b in pins.items())
        assert all(word[x]^word[y]==b for (x,y),b in equations)
        assert literal_loss(printed,word,set(word))==price
        a,b,c=MeasuredNativeRepair(reader,pins,equations).prices.prices(named).actual
        prices.append(repeats*(a+b)+c)
        words.append(word)
        print("occupied pair bits",tuple(word[v] for v in pair),flush=True)
    assert rates[0]-rates[1]-2*model.fiber.logical_count*law.q > F(1,2)
    p,n,clauses,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(costs)==prices
    assert (repeats,p,n,clauses)==(791,1053170,(317049771,411835071)[decorated],p*(570,750)[decorated])
    assert costs==((2880090,3048573),(2906110,2972554))[decorated]
    print("native replay",decorated,repeats,p,n,clauses,costs,flush=True)


if __name__=="__main__":
    for arg in sys.argv[1:] or ("bare","decorated"):
        if arg not in ("bare","decorated"):
            raise ValueError(arg)
        physical(arg=="decorated")
