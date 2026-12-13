"""A signed physical XOR query at a Fano root with three measured branches."""

from fractions import Fraction
from random import Random

from all_matching_sizes_on_measured_sat_prism_ports import ReceivedMonomerReference
from branching_syndrome_tables_on_the_measured_sat_prism import BranchReference
from check_blind_independent_set_laws_on_numbered_prisms import scramble, stream_digest
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_fano_ports_on_branching_measured_prisms import port_instance
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_shore_syndrome_intersections_on_numbered_sat_prisms import observed, incumbents
from disjoint_name_pairs_at_the_original_planar_sat_floor import saturated_component_checks
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference
from signed_prism_ports_as_general_perfect_matchings import GeneralMatchingReference


def signal(columns):
    """Literal multiplicities of every possible assignment of active A-indicators."""
    sums = [[0,0],[0,0]]
    marker = 1 << (max(columns).bit_length()-1)
    for word in range(1<<len(columns)):
        value = 0
        active = word
        while active:
            bit = active & -active
            value ^= columns[bit.bit_length()-1]
            active ^= bit
        if value in (0,marker):
            sums[int(bool(value))][word>>(len(columns)-1)] += 1<<(len(columns)-word.bit_count())
    return sums


def received(decorated):
    job = port_instance(1,1,4,roots_only=True)
    assert len(job.columns)==len(job.prism.edges)==18
    expected = signal(job.columns)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=715139+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(395701)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    print("layout, rows, digest, R, logical masses",decorated,len(case.native.printed),
          stream_digest(case.native.printed),repeats,expected,flush=True)
    jobs = [observed(case,job.rows,job.probe,t) for t in range(2)]
    assert jobs[0][1] == jobs[1][1]
    assert [s for s,b in jobs[0][0]] == [s for s,b in jobs[1][0]]
    assert sum(c!=d for c,d in zip(jobs[0][0],jobs[1][0]))==1

    for sign,(obs,query) in enumerate(jobs):
        model = BranchReference(reader,pins,obs,weight=weight,width_limit=2)
        active, = [s for s in model.minima.shores if s.count]
        assert active.width == 2
        assert all(len(t)==1<<w for t,w in zip(active.tables,active.cuts.widths,strict=True))
        rows = saturated_component_checks(reader.native,model.ref,obs)
        assert len(rows)==len(model.fiber.logical)==len(job.rows)
        assert model.g == sum(expected[sign])
        p,(lo,hi) = model.measured_pair(query)
        assert p == Fraction(expected[sign][1],model.g)
        assert lo<=p<=hi and hi-lo<Fraction(1,1<<3000)
        before = MeasuredShoreReference(reader,pins,obs,weight=weight)
        prior, = [s for s in before.minima.shores if s.count]
        assert prior.width>=3 and before.g == model.g and before.measured_pair(query)==(p,(lo,hi))
        expect_error(lambda: MeasuredShoreReference(reader,pins,obs,weight=weight,width_limit=2),
                     "syndrome width")
        incumbents(reader,pins,obs,weight)
        expect_error(lambda: ReceivedMonomerReference(reader,pins,obs,weight=weight),"arity at least three")
        expect_error(lambda: GeneralMatchingReference(reader,pins,obs,weight=weight),"more than two")
        affine = BranchReference(reader,pins,scramble(obs,549),weight=weight,width_limit=2)
        assert affine.g == model.g and affine.fiber.lift_count==model.fiber.lift_count
        print("sign, restricted ranks, observed pairs, XOR probability, earlier and new widths, query",
              sign,len(rows),len(obs),p,prior.width,active.width,query,flush=True)
        seed = 91017+2*decorated+sign
        drawn = model.draw(Random(seed))
        xy = model.draw_pair(query,Random(seed))
        bits = original_bits(reader,drawn)
        assert tuple(bits[v] for v in query)==xy
        repair = MeasuredNativeRepair(reader,pins,obs)
        words,pivots,total,scores = score_pair(reader,case,pins,obs,repeats,
                                              (drawn,repair.repair(drawn).word),repair)
        fixed = tuple(words[1][v] for v in query)
        assert sum(fixed)%2 == sum(xy)%2 and 16*scores[1]<45*pivots
        print("sample pair, repair pair, pivots, rows per word, scores",xy,fixed,pivots,total,scores,flush=True)


if __name__=="__main__":
    for layout in (False,True):
        received(layout)
