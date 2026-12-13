"""Restore both actual SAT shores on compact signed degree-four inputs."""

from fractions import Fraction
from random import Random

from branching_syndrome_tables_on_the_measured_sat_prism import BranchReference
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_frustrated_cubic_laws_on_original_prism_clauses import linear_counts
from check_frustrated_degree_four_prism_hubs import carrier
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import CutWork,CutShore,MeasuredCutReference
from four_valent_hubs_in_signed_prism_cut_laws import SignedHubReference
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from information_bases_on_surviving_measured_prism_shores import PackedPrismReference
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from signed_cubic_cuts_of_the_measured_sat_prism import SignedCubicReference


def audit(layout):
    rich,_ = triangle_rich_cubic(carrier().prism)
    case = independent_set_print(rich,layout,repeats=1,seed=8041+layout)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(423)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    print("layout, rows, digest, R",layout,len(case.native.printed),
          stream_digest(case.native.printed),repeats,flush=True)
    signatures = []
    for i,expected in enumerate(([2165130,7617321],[2539107,6495390],[1968300,6495390])):
        job = carrier(reverse=i==1,contest=i==2)
        obs,query = observed(case,job.rows,job.probe,0)
        signatures.append((obs,query))
        model = SignedHubReference(reader,pins,obs,weight=weight)
        expect_error(lambda:SignedCubicReference(reader,pins,obs,weight=weight),"cubic presentation")
        expect_error(lambda:MeasuredCutReference(reader,pins,obs,weight=weight),"")
        assert len(model.shores)==2 and (model.core is None)==(i==2)
        assert model.comparison is None
        assert all(len(s.stars)==7 and len(s.eliminate)==4 and not s.discarded for s in model.shores)
        assert model._checked_tap(query)
        bad = [s for s in model.shores if s.loss(s.witness)]
        assert len(bad)==1+(i==2)
        for s in bad:
            expect_error(lambda:CutShore(model.law,s.old,model.fiber.logical),"frustrated")
        masses = sorted(sum(a.scale>>a.loss(x) for x in range(1<<a.h)) for a in model.shores)
        assert masses==expected
        tree = BranchReference(reader,pins,obs,weight=weight)
        packed = PackedPrismReference(reader,pins,obs,weight=weight)
        assert tree.g==sum(masses)
        p,(lo,hi) = tree.measured_pair(query)
        assert p==Fraction(masses[0],sum(masses)) and hi-lo<Fraction(1,1<<2000)
        assert linear_counts(tree,obs,query)==[(1-p)/2,p/2,p/2,(1-p)/2]
        w = CutWork()
        seed = 5863+2*i+layout
        exterior = model.draw(Random(seed),work=w)
        xy = model.draw_pair(query,Random(seed))
        named = original_bits(reader,exterior)
        assert tuple(named[v] for v in query)==xy
        assert (w.rounds and not w.shared) if i==2 else (w.shared and not w.rounds)
        print("variant, pairs, query, masses, XOR, packed, cost",
              i,len(obs),query,masses,p,float(packed.bound),w,flush=True)
        repair = MeasuredNativeRepair(reader,pins,obs)
        words,pivots,total,scores = score_pair(reader,case,pins,obs,repeats,
                                              (exterior,repair.repair(exterior).word),repair)
        fixed = tuple(words[1][v] for v in query)
        assert 16*scores[1]<45*pivots
        print("sample, repair, pivots, rows, scores",xy,fixed,pivots,total,scores,flush=True)
    (a,q),(b,r),other = signatures
    assert q==r and [e for e,s in a]==[e for e,s in b]
    assert sum(x!=y for x,y in zip(a,b,strict=True))==1


if __name__=="__main__":
    for decorated in (False,True):
        audit(decorated)
