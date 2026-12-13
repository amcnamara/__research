"""Independently read every signed switch and both levels of the physical parity receiver."""

from fractions import Fraction
from random import Random

from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count, spins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import (
    independent_set_print, triangle_rich_cubic,
)
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from two_name_prism_files_for_oracle_compilation import parity_prism, programmed_observations
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference


def logical():
    checked = 0
    for width in range(1, 9):
        base = parity_prism(width, 0)
        first = len(base.checks)-3*width
        for signs in range(1 << width):
            program = parity_prism(width, signs)
            assert program.probe == base.probe
            changes = []
            for pos, (a, b) in enumerate(zip(base.checks, program.checks, strict=True)):
                assert a[:2] == b[:2]
                if a != b:
                    changes.append(pos)
            assert changes == [first+3*i for i in range(width) if signs >> i & 1]
            valid = []
            for word in range(1 << (width+1)):
                def active(literal):
                    return ((word >> (abs(literal)-1)) & 1) ^ (literal < 0)
                if all(sum(map(active, row)) == 1 for row in program.circuit.clauses):
                    valid.append(word)
            unique, = valid
            assert unique >> width == signs.bit_count() % 2
            checked += 1
    print("Exact local sign masks with unique selected parity", checked, flush=True)


def received(decorated):
    jobs = [parity_prism(2, w) for w in range(4)]
    rich, _ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=82022+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(64093)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    assert weight < Fraction(1, 1 << (7*repeats))
    template, probe = jobs[0].physical(case)
    positions = [30*(len(jobs[0].checks)-6+3*j) for j in (0, 1)]
    assert len(template) == 494 and len({v for pair, _ in template for v in pair}) == 988
    assert all(v not in pins for v in probe)
    assert all(set(probe).isdisjoint(pair) for pair, _ in template)
    answers = []
    registered = []
    for mask, job in enumerate(jobs):
        obs = programmed_observations(template, positions, mask)
        assert (obs, probe) == job.physical(case)
        # The inference below receives the clauses, frame pins, observations and probe only.
        model = ComparedPrismReference(reader, pins, obs, weight=weight)
        assert model.floor == model.law.floor
        assert len(model.fiber.logical) == 16
        counts = tuple(sector_count(model, NamedParityFiber(
            reader.native, model.ref, obs+((probe, out),))) for out in (0, 1))
        flag = int(counts[1] > 0)
        assert counts[flag] == job.ground_factor == 34992 and counts[1-flag] == 0
        assert flag == mask.bit_count() % 2
        joint = []
        for pair_bits in range(4):
            fixed = tuple(((v,), (pair_bits >> j) & 1) for j, v in enumerate(probe))
            fiber = NamedParityFiber(reader.native, model.ref, obs+fixed)
            assert 2*fiber.lift_count == model.fiber.lift_count
            joint.append(sector_count(model, fiber))
        assert joint == [counts[0], counts[1], counts[1], counts[0]]
        answers.append((flag, counts))
        state = model.draw(Random(340+mask))
        assert model.law.energy(spins(model, state)) == model.floor
        repair = MeasuredNativeRepair(reader, pins, obs)
        corrected = repair.repair(state)
        assert spins(model, corrected.word) == spins(model, state)
        words, pivots, rows, costs = score_pair(
            reader, case, pins, obs, repeats, (state, corrected.word), repair)
        assert all(word[probe[0]] ^ word[probe[1]] == flag for word in words)
        assert 16*costs[1] < 45*pivots
        registered.append(costs)
        print("Switch mask, raw readout, sample and repaired native loss", mask, flag, costs, flush=True)
    print("Decorated, N, R, observation indices (zero based), physical names, sector counts,",
          "registered pivots/rows and four cost pairs", decorated, len(rich), repeats,
          positions, probe, answers, pivots, rows, registered, flush=True)


if __name__ == "__main__":
    logical()
    for variant in (False, True):
        received(variant)
