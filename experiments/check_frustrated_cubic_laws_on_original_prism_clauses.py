"""Check both normalized selectors on the actual signed numbered one-layer files."""

from fractions import Fraction
from random import Random

from branching_syndrome_tables_on_the_measured_sat_prism import BranchReference
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed
from check_signed_cubic_indicator_recovery import carrier
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import CutShore,MeasuredCutReference,CutWork
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from information_bases_on_surviving_measured_prism_shores import PackedPrismReference
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreCounts
from signed_cubic_cuts_of_the_measured_sat_prism import SignedCubicReference


def linear_counts(model,obs,query):
    """Recompute all four lifted masses with the independent path implementation."""
    result = []
    for i in range(4):
        pins = (((query[0],),i>>1),((query[1],),i&1))
        fixed = NamedParityFiber(model.native,model.ref,obs+pins)
        counts = ShoreCounts(model.law,fixed,model.law.N.bit_length())
        result.append(Fraction(counts.count*fixed.lift_count,model.g*model.fiber.lift_count))
    return result


def audit(layout,joint=0):
    rich,_ = triangle_rich_cubic(carrier(joint=joint).prism)
    case = independent_set_print(rich,layout,repeats=1,seed=6331+layout)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(7861)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    print("layout, rows, digest, R",layout,len(case.native.printed),
          stream_digest(case.native.printed),repeats,flush=True)
    signatures = []
    for variant in (False,True):
        prism = variant and not joint
        reverse = variant and bool(joint)
        job = carrier(prism_second=prism,joint=joint,reverse=reverse)
        obs,query = observed(case,job.rows,job.probe,0)
        signatures.append((obs,query))
        model = SignedCubicReference(reader,pins,obs,weight=weight)
        assert (model.core is None)==(prism or joint>1) and len(model.shores)==2
        assert sorted(a.triples for a in model.shores)==([12,12] if joint>1 else [6,6+prism])
        assert (model.comparison is not None)==(joint>1)
        if joint>1:
            assert len(model.comparison[1])==joint
            assert all(len(m)==1 and Fraction(min(m[0]),max(m[0]))==Fraction(46,51)
                       for outside,m in model.comparison[1])
        expect_error(lambda:MeasuredCutReference(reader,pins,obs,weight=weight),"")
        bad = max(model.shores,key=lambda a:a.loss(a.witness))
        expect_error(lambda:CutShore(model.law,bad.old,model.fiber.logical),"frustrated")
        assert model._checked_tap(query)
        masses = sorted(sum(a.scale>>a.loss(x) for x in range(1<<a.h)) for a in model.shores)
        if joint==2:
            assert masses==([460759347,1124529156] if reverse else [374843052,1382278041])
        elif reverse:
            assert masses==[12393,33534]
        else:
            assert masses==[11178,33534 if prism else 37179]
        before = BranchReference(reader,pins,obs,weight=weight)
        packed = PackedPrismReference(reader,pins,obs,weight=weight)
        assert before.g==sum(masses)
        p,(lo,hi) = before.measured_pair(query)
        assert p==Fraction(masses[0],sum(masses)) and hi-lo<Fraction(1,1<<2000)
        assert linear_counts(before,obs,query)==[(1-p)/2,p/2,p/2,(1-p)/2]
        w = CutWork()
        seed = 198523+2*variant+layout+11*joint
        exterior = model.draw(Random(seed),work=w)
        xy = model.draw_pair(query,Random(seed))
        named = original_bits(reader,exterior)
        assert tuple(named[v] for v in query)==xy
        assert (w.rounds and not w.shared) if prism else (w.shared and not w.rounds)
        print("prism, switched cells, reversed, pairs, query, masses, XOR, packed, cost",
              prism,joint,reverse,len(obs),query,masses,p,float(packed.bound),w,flush=True)
        repair = MeasuredNativeRepair(reader,pins,obs)
        words,pivots,total,scores = score_pair(reader,case,pins,obs,repeats,
                                              (exterior,repair.repair(exterior).word),repair)
        fixed = tuple(words[1][v] for v in query)
        assert 16*scores[1]<45*pivots
        print("sample, repair, pivots, rows, scores",xy,fixed,pivots,total,scores,flush=True)
    if joint:
        (a,q),(b,r) = signatures
        assert q==r and [e for e,s in a]==[e for e,s in b]
        assert sum(x!=y for x,y in zip(a,b,strict=True))==joint


if __name__=="__main__":
    for decorated in (False,True):
        for cells in (0,1,2):
            audit(decorated,cells)
