"""Challenge adaptive half choices and the physical single-bit channel on two signed copies of one prism."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_cover_probabilities_of_measured_sat_prisms import closed_count, cover, enumerate_edge, feature_word
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_signed_cover_samples_on_original_sat_prisms import (
    RepeatedRows, example_ground, lift_uniformly, read_word, signed_bundles,
)
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from reading_one_cover_choice_from_a_conditioned_sat_prism import find_cover, next_choice
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def finite_laws():
    all_triples = tuple(product(range(2), range(2, 4), range(4, 6)))
    estimates = {}
    stats = Counter()
    for count in range(9):
        for triples in combinations(all_triples, count):
            choice = next_choice(2, triples)
            if choice is None:
                continue
            job = choice.job
            counts = Counter()
            covered_halves = set()
            for selection in range(1 << count):
                y = feature_word(selection, job)
                true_count = sum((selection >> i) & 1 for i in choice.first)
                bit = y[choice.feature]
                assert bit == true_count % 2
                stats['even nonempty prefixes'] += int(true_count > 0 and bit == 0)
                counts[sum(y[:job.weighted]), bit] += closed_count(job, y)
                if cover(selection, triples, 2):
                    assert true_count in (0, 1)
                    covered_halves.add(bit)
            best = min(cost for cost, _ in counts)
            p = Fraction(counts[best, 1], counts[best, 0] + counts[best, 1])
            estimates[triples] = p
            stats['probabilities'] += 1
            stats['flat prefix queries'] += int(choice.feature >= job.weighted)
            if covered_halves:
                for shift in (Fraction(-1, 4), Fraction(1, 4)):
                    assert int(p + shift >= Fraction(1, 2)) in covered_halves
                stats['tied or overlapping choices'] += int(len(covered_halves) == 2)
    for count in range(9):
        for triples in combinations(all_triples, count):
            possible = any(cover(s, triples, 2) for s in range(1 << count))
            for sign in (-1, 1):
                def perturbed(query):
                    p = estimates[query.job.triples]
                    return min(1, max(0, p + Fraction(sign, 4)))
                answer = find_cover(2, triples, perturbed)
                assert (answer is not None) == possible
                if possible:
                    assert set(answer) <= set(triples) and cover(3, answer, 2)
                stats['adaptive searches'] += 1
    assert all(stats[key] > 0 for key in ('flat prefix queries', 'even nonempty prefixes',
                                          'tied or overlapping choices'))
    print(dict(stats), flush=True)


def physical(decorated):
    left = ((0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5))
    choices = [next_choice(2, left + (last,)) for last in ((1, 3, 5), (1, 2, 4))]
    graph = choices[0].job.graph
    table = enumerate_edge(graph)
    rich, _ = triangle_rich_cubic(graph)
    case = independent_set_print(rich, decorated, repeats=1, seed=74511 + decorated)
    groups = signed_bundles(case)
    frame = case.frame(0, Random(64571))
    pins = physical_pins(case, frame)
    reader = NumberedCyclicSAT(case.native.printed)
    scoring = RepeatedRows(case, 2 * len(rich) + 31)
    for choice, expected in zip(choices, (1, 0), strict=True):
        job = choice.job
        assert choice.feature >= job.weighted and len(choice.first) == 2
        printed, fixed, evidence, (name,), sign = choice.oracle_arguments(case, pins, one_lane=True)
        original, old_fixed, old_evidence, sites, offset = choice.oracle_arguments(case, pins, one_lane=False)
        assert original is printed is case.native.printed and fixed is old_fixed is pins
        assert sign == 0 and len(sites) == 60
        occurrences = Counter(v for row, _ in evidence for v in row)
        assert max(occurrences.values()) <= 3 and occurrences[name] == 2
        assert max(len(row) for row, _ in evidence) <= 180
        probe = MeasuredNativeRepair(reader, pins, evidence)
        assert probe.rank == 1 and probe.fiber.lift_count == 1 << (29 * len(rich) - 1)
        winners = [s for s in range(1 << len(job.triples)) if cover(s, job.triples, 2)]
        assert len(winners) == 1
        y = feature_word(winners[0], job)
        assert y[choice.feature] == expected
        spin = example_ground(job, y, table)
        source = lift_uniformly(case, frame, spin, Random(326717))
        got = probe.repair(source).word
        _, named = case.native.complete(got)
        assert read_word(named, case, job, groups) == (spin, y)
        assert named[name] == expected and all(named[v] == bit for v, bit in pins.items())
        assert all(sum(named[v] for v in row) % 2 == bit for row, bit in evidence)
        assert all(sum(named[v] for v in row) % 2 == bit for row, bit in old_evidence)
        assert (sum(named[v] for v in sites) + offset) % 2 == named[name]
        raw_cost, expanded = scoring.price(named)
        assert 16 * expanded < 45 * scoring.pivots
        # A second lane in the same old endpoint bundle restores its whole parity.
        other = next(abs(v) for v in groups[0] if abs(v) != name)
        changed = dict(named)
        changed[name] ^= 1
        changed[other] ^= 1
        assert read_word(changed, case, job, groups) == (spin, y)
        assert all(sum(changed[v] for v in row) % 2 == bit for row, bit in old_evidence)
        assert sum(sum(changed[v] for v in row) % 2 != bit for row, bit in evidence) == 2
        print('layout, prefix coordinate, received raw bit, value, rank, base/repeated literal costs',
              decorated, choice.feature, name, expected, probe.rank, raw_cost, expanded, flush=True)


if __name__ == '__main__':
    finite_laws()
    for layout in (False, True):
        physical(layout)
