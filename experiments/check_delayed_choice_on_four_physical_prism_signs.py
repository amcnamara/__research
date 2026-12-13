"""A signed four-port prism, two answer classes, and a majority restriction on the same host."""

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
from two_name_prism_files_for_oracle_compilation import programmed_observations
from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    ComparedPrismReference, GuardedExactOne, compile_exact_one_prism,
)


def raw_program(mask):
    """Read d XOR ((c XOR a) AND (c XOR b)) from the four sign changes c,a,b,d."""
    def sign(lit, i):
        return -lit if mask >> i & 1 else lit
    rows = ((1, 1, -1), (sign(1, 0), 1, -2), (sign(2, 1), 1, -3),
            (4, 5, 3), (6, 7, -3), (5, 7, sign(-2, 2)), (sign(7, 3), 1, -8))
    return compile_exact_one_prism(GuardedExactOne(8, rows, 8))


def moment(prior, subset):
    return sum(p*(-1)**((s & subset).bit_count()) for s, p in prior.items())


def laws(observed):
    # Work with the actual raw sign convention. The symmetric coordinate x flips a,b,d.
    by_class = [{}, {}]
    for raw, decision in observed.items():
        c, a, b, d = (raw >> i & 1 for i in range(4))
        if d == c:
            assert decision == int(c+a+b >= 2)
        x = raw ^ 14
        assert decision == (int((x & 7) not in (0, 7)) ^ (x >> 3))
        if x.bit_count() != 2:
            assert decision == (x.bit_count() % 3 != 0)
            by_class[decision][raw] = Fraction(1, 3 if x in (0, 15) else 6)
    assert all(sum(prior.values()) == 1 for prior in by_class)
    uniform = [{s: Fraction(1, 8) for s, bit in observed.items() if bit == h}
               for h in range(2)]
    def difference(pair):
        return [moment(pair[0], s)-moment(pair[1], s) for s in range(16)]
    gap = difference(by_class)
    assert all(gap[s] == 0 for s in range(16) if s.bit_count() <= 2)
    assert {abs(gap[s]) for s in range(16) if s.bit_count() == 3} == {Fraction(4, 3)}
    assert abs(difference(uniform)[8]) == 1
    return by_class


def logical():
    answers = {}
    for mask in range(16):
        def good(word):
            def value(lit):
                return (word >> (abs(lit)-1) & 1) ^ (lit < 0)
            return all(sum(map(value, row)) == 1 for row in rows)
        rows = raw_program(mask).circuit.clauses
        chosen, = [word for word in range(256) if good(word)]
        answers[mask] = chosen >> 7
    print("Logical outputs and priors", answers, laws(answers), flush=True)


def physical(decorated):
    jobs = [raw_program(w) for w in range(16)]
    rich, _ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=45321+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(74)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    template, probe = jobs[0].physical(case)
    first = len(jobs[0].checks)-21
    positions = [30*(first+j) for j in (3, 6, 17, 18)]
    assert len({v for pair, _ in template for v in pair}) == 2*len(template)
    assert all(v not in pins for v in probe)
    assert all(set(probe).isdisjoint(pair) for pair, _ in template)
    print("Layout, logical size, R, targets, four zero-based positions, probe", decorated,
          len(rich), repeats, len(template), positions, probe, flush=True)
    observed = {}
    for mask, job in enumerate(jobs):
        obs = programmed_observations(template, positions, mask)
        assert (obs, probe) == job.physical(case)
        model = ComparedPrismReference(reader, pins, obs, weight=weight)
        assert model.floor == model.law.floor
        counts = tuple(sector_count(model, NamedParityFiber(
            reader.native, model.ref, obs+((probe, out),))) for out in (0, 1))
        flag = int(counts[1] > 0)
        assert counts[flag] == job.ground_factor and counts[1-flag] == 0
        observed[mask] = flag
        if mask in (0, 15):
            state = model.draw(Random(1782+mask))
            assert model.law.energy(spins(model, state)) == model.floor
            repair = MeasuredNativeRepair(reader, pins, obs)
            corrected = repair.repair(state)
            assert spins(model, corrected.word) == spins(model, state)
            words, pivots, rows, costs = score_pair(
                reader, case, pins, obs, repeats, (state, corrected.word), repair)
            assert all(word[probe[0]] ^ word[probe[1]] == flag for word in words)
            assert 16*costs[1] < 45*pivots
            print("Received sign mask, sectors, P, rows, draw and repair", mask, counts,
                  pivots, rows, costs, flush=True)
            del words, repair
    classes = laws(observed)
    assert 0 in classes[0] and 15 in classes[1]
    print("Received decisions and common successful sector mass", observed, jobs[0].ground_factor,
          flush=True)


if __name__ == "__main__":
    logical()
    for layout in (False, True):
        physical(layout)
