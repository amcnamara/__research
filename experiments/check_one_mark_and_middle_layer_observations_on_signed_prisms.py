"""One mark on either side, both provisional marks, and the two middle majority layers."""

from random import Random

from check_delayed_choice_on_four_physical_prism_signs import raw_program
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_signed_cover_samples_on_original_sat_prisms import RepeatedRows
from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count, spins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import (
    independent_set_print, triangle_rich_cubic,
)
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from two_name_prism_files_for_oracle_compilation import programmed_observations
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference


def run(decorated):
    job = raw_program(0)
    rich, _ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=45321+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(74)))
    assert reader.fibers.pinned == case.fiber.pinned
    repeats = 2*len(rich)+31
    price = RepeatedRows(case, repeats)
    weight = grid_weight(COLD_CELL)**repeats
    template, names = job.physical(case)
    positions = (510, 600, 930, 960)
    groups = ((2, 4), (1, 8))
    middle = tuple(tuple(w | ((w & 1) << 3) for w in range(8) if w.bit_count() == h+1)
                   for h in (0, 1))
    provisional = {left | right for left in groups[0] for right in groups[1]}
    all_masks = provisional | {0} | set().union(*groups, *middle)
    assert len(all_masks) == 13
    print("Layout, short stream, digest, pivots, repeated rows, probe", decorated, len(price.rows),
          price.digest, price.pivots, int(price.copies.sum()), names, flush=True)
    observations = {}
    for mask in sorted(all_masks):
        obs = programmed_observations(template, positions, mask)
        assert (obs, names) == raw_program(mask).physical(case)
        model = ComparedPrismReference(reader, pins, obs, weight=weight)
        assert model.floor == model.law.floor
        counts = tuple(sector_count(model, NamedParityFiber(
            reader.native, model.ref, obs+((names, out),))) for out in (0, 1))
        bit = int(counts[1] > 0)
        assert counts[bit] == 27648 and counts[1-bit] == 0
        named = model.draw(Random(9011+mask))
        repair = MeasuredNativeRepair(reader, pins, obs)
        other = repair.repair(named).word
        assert model.law.energy(spins(model, named)) == model.floor
        assert spins(model, named) == spins(model, other)
        costs = []
        for target in (named, other):
            literal, word = reader.native.complete(target)
            assert all(word[v] == a for v, a in pins.items())
            assert all(word[u]^word[v] == val for (u, v), val in obs)
            disclosure = sum(((word[template[i][0][0]] ^ word[template[i][0][1]]) ^
                              template[i][1]) << j for j, i in enumerate(positions))
            assert disclosure == mask and word[names[0]] ^ word[names[1]] == bit
            short, total = price.price(word)
            a, b, c = repair.prices.prices(target).actual
            assert short == literal and total == repeats*(a+b)+c
            costs.append(total)
            del word
        assert 16*costs[1] < 45*price.pivots
        observations[mask] = (bit, *costs)
        print("Disclosed mask, XOR, draw, repair", mask, *observations[mask], flush=True)
    for classes in (groups, middle):
        for h, members in enumerate(classes):
            assert all(observations[w][0] == h for w in members)
    for x in groups[0]:
        for y in groups[1]:
            assert x | y in provisional
            assert observations[(x | y) & ~x][0] != observations[(x | y) & ~y][0]
    print("Draws passing, max repair", sum(16*r[1] < 45*price.pivots for r in observations.values()),
          max(r[2] for r in observations.values()), flush=True)


if __name__ == "__main__":
    run(False)
    run(True)
