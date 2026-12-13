"""Two opposing signed taps, with every logical equation installed using disjoint name pairs."""

from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_blind_independent_set_laws_on_numbered_prisms import scramble, stream_digest
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from conditioning_on_exceptional_vertices_in_numbered_prism_laws import exception_reference
from disjoint_name_pairs_at_the_original_planar_sat_floor import saturated_component_checks
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference, ShoreCounts
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference


def signed_blocks(k):
    if k < 2 or k % 2:
        raise ValueError("expected a positive even square side")
    size = k*k
    prism = nx.circular_ladder_graph(size)
    colors = nx.bipartite.color(prism)
    edges = list(prism.edges())
    rows = []
    for r in range(k):
        for c in range(k):
            top, bottom = r*k+c, size+c*k+r
            rows.append(((top, bottom), colors[top] ^ colors[bottom]))

    # An internal pair cover on a rung's first middle selects just this old shore.
    rung = next(i for i, (u,v) in enumerate(edges) if abs(u-v) == size)
    rows.append(((len(prism)+12*rung,), colors[edges[rung][1]]))

    def active(edge):
        return len(prism) + 12*edge + (0 if colors[edges[edge][0]] else 5)

    copies = 2*k+1
    long_row = []
    for block in range(k):
        copies_at = [active(k*j+block) for j in range(copies)]
        for left, right in zip(copies_at, copies_at[1:]):
            rows.append(((left+4, right+3), 0))
        long_row.append(copies_at[0]+3)
    marker = active(k*copies)
    rows.append((tuple(long_row+[marker+3]), 0))
    assert len({v for scope, _ in rows for v in scope}) == sum(len(scope) for scope, _ in rows)
    return prism, rows, marker+4


def observed(case, rows, probe, target):
    matching = []
    for row, (scope, rhs) in enumerate(rows):
        # Two crossing lanes per bundle suffice for one connected saturated component.
        bundles = []
        rhs ^= target if row == len(rows)-1 else 0
        for vertex in scope:
            names, offset = physical_spin_check(case, (vertex,), 0)
            assert len(names) == 30
            rhs ^= offset
            bundles.append(names)
            matching.extend(((names[i], names[i+1]), 0) for i in range(2,30,2))
        for j, names in enumerate(bundles):
            matching.append(((names[0], bundles[j-1][1]), rhs if j == 0 else 0))

    names, offset = physical_spin_check(case, (probe,), 0)
    matching.extend(((names[i], names[i+1]), offset if i == 0 else 0) for i in range(0,28,2))
    Random(91255).shuffle(matching)
    used = {v for pair, _ in matching for v in pair}
    assert len(used) == 2*len(matching) and used.isdisjoint(names[-2:])
    return tuple(matching), names[-2:]


def count_oracle(k, target):
    copies = 2*k+1
    total = (2**copies+1)**k
    even = (total + (2**copies-1)**k)//2
    sectors = (even, total-even)
    spare = 3*k*k - k*copies - 1
    return tuple(3**spare * (2-bit) * sectors[target ^ bit] for bit in (0,1))


def independent_lift_counts(model, observations, query):
    results = []
    for a, b in product((0,1), repeat=2):
        extra = (((query[0],), a), ((query[1],), b))
        fixed = NamedParityFiber(model.native, model.ref, observations + extra)
        counts = ShoreCounts(model.law, fixed, 4)
        results.append(Fraction(counts.count * fixed.lift_count, model.g * model.fiber.lift_count))
    return results


def measured_ground(model):
    live, = [s for s in model.minima.shores if s.count]
    words = {live.unrank(i) for i in range(live.count)}
    assert len(words) == model.g
    assert all(assignment_syndrome(model.fiber.columns, x) == model.fiber.target
               and model.law.energy(x) == model.law.floor for x in words)
    return live


def incumbents(reader, pins, obs, weight):
    expect_error(lambda: ComparedPrismReference(reader, pins, obs, weight=weight), "more than two")
    expect_error(lambda: ReceivedMatchingReference(reader, pins, obs, weight=weight), "arity at least three")
    expect_error(lambda: exception_reference(reader, pins, obs, weight=weight), "interior feature")


def received(decorated):
    k = 2
    prism, rows, probe = signed_blocks(k)
    rich, _ = triangle_rich_cubic(prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=92572+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(759339)))
    repeats = 2*len(rich) + 31
    weight = grid_weight(COLD_CELL)**repeats
    print("numbered layout, digest, R", decorated, stream_digest(reader.native.printed), repeats, flush=True)
    settings = [observed(case, rows, probe, target) for target in (0,1)]
    assert settings[0][1] == settings[1][1]
    assert [v for v, _ in settings[0][0]] == [v for v, _ in settings[1][0]]
    assert sum(a != b for a,b in zip(settings[0][0], settings[1][0])) == 1
    for target, (obs, query) in enumerate(settings):
        model = MeasuredShoreReference(reader, pins, obs, weight=weight, width_limit=2)
        assert len(model.law.join.pieces) == 1
        assert len(model.fiber.logical) == len(rows)
        checks = saturated_component_checks(reader.native, model.ref, obs)
        assert sorted((row,b) for _,row,b in model.fiber.logical) == list(checks)
        assert max(row.bit_count() for row,_ in checks) == k+1
        assert model.fiber.lift_count == 1 << (29*len(rich)-len(obs)+len(rows))
        live = measured_ground(model)
        assert live.excess == 1 and live.width == 2
        masses = count_oracle(k, target)
        assert model.g == sum(masses)
        high, (lo, hi) = model.measured_pair(query)
        assert high == Fraction(masses[1], sum(masses))
        assert lo <= high <= hi and hi-lo < Fraction(1, 1<<2000)
        assert independent_lift_counts(model, obs, query) == [
            Fraction(masses[a^b], 2*sum(masses)) for a,b in product((0,1), repeat=2)]
        incumbents(reader, pins, obs, weight)
        expect_error(lambda: model.draw_pair(obs[0][0], Random(7)), "disjoint")
        expect_error(lambda: MeasuredShoreReference(reader, pins, obs, weight=weight, width_limit=1),
                     "syndrome width")
        dense = scramble(obs, 515732)
        combined = MeasuredShoreReference(reader, pins, dense, weight=weight, width_limit=2)
        assert combined.g == model.g and combined.fiber.lift_count == model.fiber.lift_count
        expect_error(lambda: combined.measured_pair(query), "matching")
        rng = Random(62301 + target + 8*decorated)
        drawn = model.draw(rng)
        bits = original_bits(reader, drawn)
        draw_pair = model.draw_pair(query, Random(62301 + target + 8*decorated))
        assert tuple(bits[v] for v in query) == draw_pair
        repair = MeasuredNativeRepair(reader, pins, obs)
        fixed = repair.repair(drawn).word
        words, pivots, total, scores = score_pair(reader,case,pins,obs,repeats,(drawn,fixed),repair)
        assert tuple(words[0][v] for v in query) == draw_pair
        # Repair holds the full logical spins fixed. Individual untouched bits may change.
        repaired_pair = tuple(words[1][v] for v in query)
        assert sum(repaired_pair) % 2 == sum(draw_pair) % 2
        assert 16*scores[1] < 45*pivots
        print("target, observations, query, lift bits, ground sectors, probability, sample, repair, pivots, rows, scores",
              target, len(obs), query, model.fiber.lift_count.bit_length()-1, masses, high, draw_pair,
              repaired_pair, pivots, total, scores, flush=True)


if __name__ == "__main__":
    for decorated in (False, True):
        received(decorated)
