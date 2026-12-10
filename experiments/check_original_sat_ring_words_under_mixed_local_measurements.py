"""Read dense measured XORs on original ring clauses and score complete conditional SAT words."""

from fractions import Fraction
from random import Random

from check_few_field_draws_from_original_numbered_sat_stars import physical_pins, trellis_order
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds, partial_field
from check_local_syndrome_joins_on_measured_planar_sat_words import local_checks
from check_named_parities_at_the_mixed_planar_sat_ring import check_word, narrow_trellis_order
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_thermal_words_after_measuring_planar_sat_names import ForcedThermalTrial
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from local_measurement_ranks_on_numbered_cyclic_sat_sources import LocallyMeasuredReference
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import MeasuredErrorTrellis
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from canceling_unobserved_star_components_in_activity_polynomials import indices


def physical_ring(decorated):
    graph = joined_diamonds(3)
    rich,_ = triangle_rich_cubic(graph)
    case = independent_set_print(rich,decorated,repeats=1,seed=91807+decorated)
    field = partial_field(graph,set(range(4)),seam=37)
    pins = physical_pins(case,case.frame(field,Random(51273)))
    a,b,c = local_checks(graph,(0,1,2))
    mixed = [(a^b,0),(b^c,0),(a^b^c,1)]
    whole = [physical_spin_check(case,indices(row),value) for row,value in mixed]
    probes = [(whole[0][0][:1],0),(whole[0][0][-1:],1)]
    evidence = whole+probes
    reader = NumberedCyclicSAT(case.native.printed)
    warm = LocallyMeasuredReference(reader,pins,evidence,weight=Fraction(1,2))
    ref, fiber, model = warm.ref, warm.fiber, warm.minima
    assert sorted(len(names) for names,_ in whole)==[240,240,360]
    assert len(fiber.logical)==3 and len(fiber.lanes)==2
    assert model.rank==3 and max(model.local_ranks)==1 and max(model.cut_dimensions)==0
    assert warm.floor-warm.law.floor==3
    levels,old_width = sector_histograms(warm.law,fiber.columns,len(fiber.logical))
    hist = levels[fiber.target]
    assert (min(hist),hist[min(hist)]) == (warm.floor,warm.g)
    assert sum(hist.values()) == fiber.logical_count == 1 << (warm.law.N-3)
    mass = sum(n*warm.law.q**(e-warm.floor) for e,n in hist.items())
    expected = mass*fiber.lift_count*ref.weight**(ref.loss_shift+ref.repeats*warm.floor)
    initial = MeasuredErrorTrellis(reader.fibers.records,fiber,trellis_order(ref))
    width,order = narrow_trellis_order(ref,initial)
    trellis = MeasuredErrorTrellis(reader.fibers.records,fiber,order)
    assert width<=16
    trellis.prepare(width)
    assert expected==trellis.partition==warm.relative_partition(Fraction(1,100))
    trellis_cost=check_word(case,reader,pins,evidence,trellis.draw(Random(83741)))
    print("observed mixed parity ring, decorated, floor/count, all sector levels, "
          "old/initial/best trellis widths, check solves/products/entries, trellis score",
          decorated,warm.floor,warm.g,len(hist),old_width,initial.width,width,model.port_solves,
          model.products_tested,model.retained_entries,trellis_cost,flush=True)

    repeats=2*len(rich)+31
    cold=LocallyMeasuredReference(reader,pins,evidence,weight=grid_weight(COLD_CELL)**repeats)
    fresh=cold.logical_draw(Random(92273))
    assert cold.law.energy(fresh)==cold.floor
    gap,v=min((cold.law.energy(fresh^(1<<v))-cold.floor,v) for v,col in enumerate(fiber.columns)
              if col==0 and cold.law.energy(fresh^(1<<v))>cold.floor)
    hot=fresh^(1<<v)
    tape=ForcedThermalTrial(cold,(fresh,hot))
    assert cold.logical_draw(tape)==hot and tape.choices==2
    words, scores = [], []
    prices=ObservedFramePrices.received(reader)
    for j,logical in enumerate((fresh,hot)):
        named=cold.fiber.lift(logical,Random(71371+j))
        short,word=reader.native.complete(named)
        assert short==check_word(case,reader,pins,evidence,named)
        a,b,c=prices.prices(named).actual
        scores.append(repeats*(a+b)+c)
        words.append(word)
    pivots,_,rows,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert costs==tuple(scores)
    print("registered mixed ring, pivots, raw clauses, positive gap, original full scores",
          pivots,rows,gap,costs,flush=True)


if __name__=="__main__":
    for decorated in (False,True):
        physical_ring(decorated)
