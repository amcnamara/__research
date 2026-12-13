"""Recover both signs, unequal surviving shore totals, and the realized numbered query."""

from fractions import Fraction
from random import Random

import networkx as nx

from branching_syndrome_tables_on_the_measured_sat_prism import BranchReference
from check_blind_independent_set_laws_on_numbered_prisms import scramble, stream_digest
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_packed_fano_choices_on_measured_prism_shores import design
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed, incumbents
from check_thermal_correction_on_surviving_prism_shores import TailTape
from disjoint_name_pairs_at_the_original_planar_sat_floor import saturated_component_checks
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from information_bases_on_surviving_measured_prism_shores import PackedPrismReference
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from signed_prism_ports_as_general_perfect_matchings import GeneralMatchingReference


def both_shores(reader,pins,case,job,weight):
    edge = list(job.prism.edges())[0]
    colors = nx.bipartite.color(job.prism)
    slot = len(job.prism)+(0 if colors[edge[0]] else 5)+3
    probe = next(v for v in edge if colors[v])
    obs,query = observed(case,[((slot,),1)],probe,0)
    model = PackedPrismReference(reader,pins,obs,weight=weight)
    n = len(job.prism.edges())
    assert len(model.shores)==2 and all(s.h==s.k==0 for s in model.shores)
    masses = sorted(s.upper for s in model.shores)
    assert masses==[3**(n-1),3**n] and all(s.lower==s.upper for s in model.shores)
    before = BranchReference(reader,pins,obs,weight=weight)
    assert before.g==sum(masses) and before.measured_pair(query)[0]==Fraction(1,4)
    counts = [0,0]
    rng = Random(3812)
    for _ in range(48):
        a,b = model.draw_pair(query,rng)
        counts[a^b] += 1
    assert min(counts)>0
    # Force a positive-energy draw on an actual admissible tape.
    logical = model.fiber.uniform_logical(Random(484))
    assert model.law.energy(logical)>model.law.floor
    tape = TailTape(model.fiber.logical_size,logical)
    assert model.logical_draw(tape)==logical and tape.steps==["tail","logical","accept"]
    print("unequal masses, tap counts, positive gap",masses,counts,
          model.law.energy(logical)-model.law.floor,flush=True)


def physical(layout):
    job = design(1)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,layout,repeats=1,seed=123723+layout)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(1524821)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    print("layout, rows, digest, R",layout,len(case.native.printed),
          stream_digest(case.native.printed),repeats,flush=True)
    both_shores(reader,pins,case,job,weight)
    jobs = [observed(case,job.rows,job.probe,t) for t in range(2)]
    assert jobs[0][1]==jobs[1][1]
    assert [s for s,_ in jobs[0][0]]==[s for s,_ in jobs[1][0]]
    assert sum(a!=b for a,b in zip(jobs[0][0],jobs[1][0]))==1
    for sign,(obs,query) in enumerate(jobs):
        model = PackedPrismReference(reader,pins,obs,weight=weight)
        s, = model.shores
        assert s.h==4 and s.k==3
        assert model.bound<26
        assert len(saturated_component_checks(reader.native,model.ref,obs))==len(job.rows)
        # The last sign rewards odd parity by 32. Before that reward
        # the two unnormalized masses are 37/32 and 5/32.
        counts = [37 << (10+5*(1-sign)),5 << (10+5*sign)]
        before = BranchReference(reader,pins,obs,weight=weight)
        p,(lo,hi) = before.measured_pair(query)
        assert before.g==sum(counts)==sum(s.scale>>s.loss(x) for x in range(16))
        assert p==Fraction(counts[1],sum(counts)) and hi-lo<Fraction(1,1<<4000)
        assert (lo>Fraction(3,4) if sign else hi<Fraction(1,4))
        assert p > Fraction(3,4) if sign else p < Fraction(1,4)
        incumbents(reader,pins,obs,weight)
        expect_error(lambda: GeneralMatchingReference(reader,pins,obs,weight=weight),"more than two")
        expect_error(lambda: PackedPrismReference(reader,pins,obs,weight=weight,trial_limit=1),
                     "certified trial budget")
        other = PackedPrismReference(reader,pins,scramble(obs,3376),weight=weight)
        shuffled, = other.shores
        assert sum(shuffled.scale>>shuffled.loss(x) for x in range(16))==before.g
        expect_error(lambda: other.draw_pair(query,Random(1561)),"matching")
        expect_error(lambda: model.draw_pair((query[0],)*2,Random(1182)),"different exterior")
        seed = 6220+2*layout+sign
        exterior = model.draw(Random(seed))
        xy = model.draw_pair(query,Random(seed))
        assert tuple(original_bits(reader,exterior)[v] for v in query)==xy
        repair = MeasuredNativeRepair(reader,pins,obs)
        words,pivots,total,scores = score_pair(reader,case,pins,obs,repeats,
                                              (exterior,repair.repair(exterior).word),repair)
        fixed = tuple(words[1][v] for v in query)
        assert sum(xy)%2==sum(fixed)%2 and 16*scores[1]<45*pivots
        print("sign, pairs, query, masses, ground XOR, trial cap",sign,len(obs),query,
              counts,p,float(model.bound),flush=True)
        print("sample, repair, pivots, clauses each, costs",xy,fixed,pivots,total,scores,flush=True)


if __name__=="__main__":
    for layout in (False,True):
        physical(layout)
