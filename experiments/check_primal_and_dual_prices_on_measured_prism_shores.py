"""Compare dual envelopes on the same indicator laws and check genuinely mixed shore proposals."""

from fractions import Fraction
from random import Random

import networkx as nx

from binary_column_base_packing import BasisEnvelope, maximum_packing
from branching_syndrome_tables_on_the_measured_sat_prism import BranchReference, acquired_coordinates
from check_fano_ports_on_branching_measured_prisms import typed
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_packed_fano_choices_on_measured_prism_shores import count_direct, design
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from information_bases_on_surviving_measured_prism_shores import InformationShore, PackedPrismReference
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import indicator_columns
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


def dual():
    for k in (1,4):
        job = design(k)
        for sign in (0,1):
            law,old,logical,_ = typed(job,sign)
            s = InformationShore(law,old,logical)
            _,_,cols,target = indicator_columns(law,old,logical)
            to_basis = acquired_coordinates(cols)
            columns = {i:to_basis(c) for i,c in enumerate(cols)}
            r = len(columns)-s.h
            assert to_basis(target)<1<<r
            packed = maximum_packing(columns,r)
            envelope = BasisEnvelope(columns,r,packed.bases,Fraction(1,3))
            assert len(packed.bases)==1 and envelope.normalizer==Fraction(4,3)**r
            mass = sum(count_direct(job,sign))
            density = Fraction(mass,3**len(law.ends))
            direct = s.upper/mass
            previous = envelope.normalizer/((1<<r)*density)
            assert previous>direct
            print("m, h, sign, primal and dual attempts",len(columns),s.h,sign,
                  float(direct),float(previous),flush=True)
    for h in range(3,501):
        # Product over a layer of multiplicity h, relative to a first basis.
        assert (1+Fraction(1,3**h))/Fraction(4,3) >= Fraction(5,6)**(h-1)


def mixtures(layout):
    prism = nx.circular_ladder_graph(4)
    rich,_ = triangle_rich_cubic(prism)
    case = independent_set_print(rich,layout,repeats=1,seed=66101+layout)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(31459)))
    colors = nx.bipartite.color(prism)
    edges = list(prism.edges())
    weight = grid_weight(COLD_CELL)**(2*len(rich)+31)

    def slot(i,other,j):
        u,_ = edges[i]
        return len(prism)+12*i+(0 if colors[u]^other else 5)+3+j

    # A two-copy equality on one shore and a three-copy equality chain on the other.
    # Every selected digit is constant one in the opposite orientation.
    rows = [((slot(0,0,0),slot(1,0,0)),0),
            ((slot(0,1,0),slot(1,1,0)),0),((slot(1,1,1),slot(2,1,0)),0)]
    probe = next(i for i in prism if colors[i])
    obs,query = observed(case,rows,probe,0)
    model = PackedPrismReference(reader,pins,obs,weight=weight)
    assert len(model.shores)==2
    price = {}
    for s in model.shores:
        assert s.h==s.k==1
        # Proposal weights, followed by the actual signed acceptance correction.
        for v in (0,1):
            assert s.envelope(v)*(1<<s.loss(v))>=1
        price[len(s.forms)] = (s.upper,sum(s.scale>>s.loss(v) for v in (0,1)))
    assert price=={2:(6*3**10,5*3**10),3:(12*3**9,9*3**9)}
    assert price[2][0]/sum(u for u,_ in price.values())==Fraction(3,5)
    prior = BranchReference(reader,pins,obs,weight=weight)
    assert prior.g==sum(m for _,m in price.values())
    assert prior.measured_pair(query)[0]==Fraction(5,8)
    assert sum(u for u,_ in price.values())/prior.g==Fraction(5,4)
    assert Fraction(3,2) < model.bound < Fraction(1501,1000)
    assert model._checked_tap(query)
    got = [0,0]
    rng = Random(3794)
    for _ in range(64):
        x = model.logical_draw(rng)
        assert model.law.energy(x)==model.law.floor
        names = model.fiber.lift(x,rng)
        got[case.logical(names)>>probe&1] += 1
    assert all(got)
    # A neutral two-copy equality has no basis and uses the uniform fallback.
    slot1,slot2 = rows[0][0]
    anti,_ = observed(case,[((slot1,slot2),1)],probe,0)
    neutral, = PackedPrismReference(reader,pins,anti,weight=weight).shores
    assert neutral.h==1 and neutral.k==0 and neutral.normalizer==2
    assert neutral.loss(0)==neutral.loss(1)==0
    assert all(neutral.attempt(rng) is not None for _ in range(32))
    # Two distinct state indicators of one edge are outside the promise.
    first = slot1-3
    bad,_ = observed(case,[((first+3,),0),((first+5,),0)],probe,0)
    expect_error(lambda:PackedPrismReference(reader,pins,bad,weight=weight),"two surviving")
    print("layout, clauses, overlapping proposals, corrected masses and probe counts",
          layout,len(case.native.printed),price,got,flush=True)


if __name__=="__main__":
    dual()
    for value in (False,True):
        mixtures(value)
