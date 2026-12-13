"""Check two different unknown shore masses on the complete numbered carrier."""

from fractions import Fraction
from random import Random

from branching_syndrome_tables_on_the_measured_sat_prism import BranchReference
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_recovered_sparse_prism_cut_laws import carrier
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import MeasuredCutReference,CutWork
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from information_bases_on_surviving_measured_prism_shores import PackedPrismReference
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def audit(s,layout):
    job = carrier(s)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,layout,repeats=1,seed=611+2*s+layout)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(7861)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    print("size, layout, rows, digest, R",s,layout,len(case.native.printed),
          stream_digest(case.native.printed),repeats,flush=True)
    obs,query = observed(case,job.rows,job.probe,0)
    opposite,unused = observed(case,job.rows,job.probe,1)
    assert query==unused and [n for n,b in obs]==[n for n,b in opposite]
    assert sum(a!=b for a,b in zip(obs,opposite,strict=True))==1
    model = MeasuredCutReference(reader,pins,obs,weight=weight)
    assert (model.core is not None)==bool(s) and len(model.shores)==2
    methods = sorted(a.method for a in model.shores)
    assert methods==(["triangle counts"]*2 if s else ["first basis","three-edge cuts"])
    expect_error(lambda:MeasuredCutReference(reader,pins,opposite,weight=weight),"frustrated")
    # This coset is still feasible. It misses only the common-shift test.
    hostile = BranchReference(reader,pins,opposite,weight=weight)
    assert hostile.g>0
    assert model._checked_tap(query)
    masses = sorted(sum(a.scale>>a.loss(x) for x in range(1<<a.h)) for a in model.shores)
    assert masses==([1495152,2601072] if s else [37179,275562])
    before = BranchReference(reader,pins,obs,weight=weight)
    packed = PackedPrismReference(reader,pins,obs,weight=weight)
    assert before.g==sum(masses) and packed.bound<8
    p,(lo,hi) = before.measured_pair(query)
    assert p==Fraction(masses[0],sum(masses)) and hi-lo<Fraction(1,1<<2000)
    w = CutWork()
    seed = 193523+2*s+layout
    exterior = model.draw(Random(seed),work=w)
    xy = model.draw_pair(query,Random(seed))
    named = original_bits(reader,exterior)
    assert tuple(named[v] for v in query)==xy
    assert (w.shared and not w.rounds) if s else (w.rounds and not w.shared)
    print("pairs, query, methods, masses, XOR, hostile total, cost",
          len(obs),query,methods,masses,p,hostile.g,w,flush=True)
    repair = MeasuredNativeRepair(reader,pins,obs)
    words,pivots,total,scores = score_pair(reader,case,pins,obs,repeats,
                                          (exterior,repair.repair(exterior).word),repair)
    fixed = tuple(words[1][v] for v in query)
    assert 16*scores[1]<45*pivots
    print("sample, repair, pivots, rows, scores",xy,fixed,pivots,total,scores,flush=True)


if __name__=="__main__":
    for test in (0,1):
        for decorated in (False,True):
            audit(test,decorated)
