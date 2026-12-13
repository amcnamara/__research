"""Recover the complete affine file and its selected XOR on each numbered host."""

from random import Random

from tagged_rings_for_exact_affine_prism_switches import TaggedRing, parity, small_masks, tagged_program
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
    ring = TaggedRing(5, (0, 1))
    job = tagged_program(ring, 0)
    rich, _ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=72210+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(781)))
    assert reader.fibers.pinned == case.fiber.pinned
    repeats = 2*len(rich)+31
    price = RepeatedRows(case, repeats)
    weight = grid_weight(COLD_CELL)**repeats
    template, names = job.physical(case)
    positions = tuple(30*(len(job.checks)-3*ring.order+3*i) for i in range(ring.order))
    assert len({v for pair, _ in template for v in pair}) == 2*len(template)
    assert all(v not in pins for v in names)
    assert all(set(names).isdisjoint(pair) for pair, _ in template)
    print("Layout, spins, R, short stream, digest, pivots, repeated rows, probe", decorated,
          len(rich), repeats, len(price.rows), price.digest, price.pivots, int(price.copies.sum()),
          names, flush=True)
    histories = tuple(small_masks(ring.order, ring.t))
    checks = 0
    files = set()
    for side in (0, 1):
        for seed in range(1 << ring.seed_bits):
            mask = ring.file(seed, side)
            obs = programmed_observations(template, positions, mask)
            program = tagged_program(ring, mask)
            assert program.physical(case) == (obs, names)
            assert mask not in files
            files.add(mask)
            disclosed = sum((obs[pos][1]^template[pos][1]) << i for i, pos in enumerate(positions))
            assert disclosed == mask
            assert parity(disclosed & 31) == side
            for history in histories:
                syndrome = ring.syndrome(history)
                assert parity(disclosed & history) == (parity(seed & syndrome)
                                                      ^ (side*ring.phase_bit(syndrome)))
                checks += 1
            a, b = ring.cut_words()
            assert parity(disclosed & a) ^ parity(disclosed & b) == side
    print("Actual positions, masks, legal history phases", positions, len(files), checks, flush=True)
    for side in (0, 1):
        mask = ring.file(19, side)
        obs = programmed_observations(template, positions, mask)
        model = ComparedPrismReference(reader, pins, obs, weight=weight)
        assert model.floor == model.law.floor
        counts = tuple(sector_count(model, NamedParityFiber(
            reader.native, model.ref, obs+((names, out),))) for out in (0, 1))
        bit = int(counts[1] > 0)
        assert counts[bit] == job.ground_factor and counts[1-bit] == 0
        assert bit == side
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
        print("Class, mask, floor counts, draw, repair", side, mask, counts, *costs, flush=True)


if __name__ == "__main__":
    run(False)
    run(True)
