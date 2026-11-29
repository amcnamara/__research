"""Integral signed-prefix trajectories, gauge calibration and direct physical circuit controls."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import factorial
from random import Random

from calibrating_signed_offsets_for_a_cold_sat_prefix import (
    corrected_prefix_bit, fixed_weight_corrected_prefix_bit,
)
from check_local_detailed_balance_on_withheld_sat_parities import (
    BIAS, WEIGHT, cut_expectation, phase, received_complete_cut,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from overlapping_matching_error_patches import dependencies, indices
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target


def row_word(rows, x):
    return sum(((x & row).bit_count() % 2) << j for j, row in enumerate(rows))


def span(basis):
    values = [0]
    for v in basis:
        values += [x ^ v for x in values]
    return values


def exact_probability(records, marked, weight):
    """Unsigned parity from the entire dual space of a small-corank control."""
    rows = [r for r, _ in records]
    signs = sum(bit << j for j, (_, bit) in enumerate(records))
    bit = 1 << len(rows)
    circuits = dependencies(rows + [marked])
    assert len(circuits) <= 8
    u = (1-weight)/(1+weight)
    top = bottom = 0
    for mask in span(circuits):
        term = phase(signs & mask) * u ** (mask & ~bit).bit_count()
        if mask & bit:
            top += term
        else:
            bottom += term
    return (1-F(top, bottom))/2


def integer_rosters():
    rows = (3, 5, 6, 9, 10, 12, 15)
    images = [row_word(rows, x) for x in range(16)]
    counts = gauges = exact = 0
    for roster in range(1 << len(rows)):
        masks = [rows[j] for j in indices(roster)]
        projected = {v & roster for v in images}
        checks = dependencies(masks)
        for h, tags in product((0, 37, 118), (0, 1, 9, 43, 72, 103)):
            one = Counter((h ^ v) & roster for v in images)
            two = Counter((h ^ tags ^ v) & roster for v in images)
            assert sum(two.values()) == 16 and set(two.values()) == {16//len(projected)}
            within = (tags & roster) in projected
            assert (one == two) == within
            assert within or not (one.keys() & two.keys())
            compressed = sum(((tags >> j) & 1) << k for k, j in enumerate(indices(roster)))
            assert within == all(phase(compressed & c) == 1 for c in checks)
            counts += 1
            gauges += int(within)
        if masks:
            mark = masks[-1]
            for h in (0, 85):
                records = tuple((r, (h >> j) & 1) for j, r in enumerate(masks[:-1]))
                masses = [256 ** sum(((x & r).bit_count() % 2) == h for r, h in records)
                          for x in range(16)]
                expected = F(sum(v for x, v in enumerate(masses) if (x & mark).bit_count()%2),
                             sum(masses))
                assert exact_probability(records, mark, WEIGHT) == expected
                exact += 1
    return counts, gauges, exact


def positive_pivots(matrix):
    matrix = [line.copy() for line in matrix]
    for i in range(len(matrix)):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i+1, len(matrix)):
            for k in range(i+1, len(matrix)):
                matrix[j][k] -= matrix[j][i] * matrix[i][k] / pivot
    return len(matrix)


def named_updates(rows, h, tags):
    short = {0: 1}
    for j, r in enumerate(rows):
        short[r] = phase(tags & (1 << j))
        for k in range(j):
            short[r ^ rows[k]] = phase(tags & ((1 << j) | (1 << k)))

    @cache
    def moment(t, mask):
        return short.get(mask, 0) * cut_expectation(rows, t, h ^ tags, mask)

    updates = hot = pivots = 0
    factor = (1 + WEIGHT)/2
    z = F(1)
    for i, mark in enumerate(rows):
        signed = phase(h & (1 << i))
        denominator = 1 + BIAS * signed * moment(i, mark)
        z *= factor * denominator
        true_chart_z = factor**(i+1)
        if i == len(rows)-1:
            true_chart_z *= 1 + phase(h ^ tags) * BIAS ** len(rows)
        assert z == true_chart_z
        for f in (0, 1, mark, mark ^ rows[0], rows[i-1], rows[(i+1) % len(rows)]):
            if (f ^ mark).bit_count() <= 120:
                assert moment(i+1, f) * denominator == moment(i, f) + BIAS*signed*moment(i, f ^ mark)
                updates += 1
    block = [0, *rows[:7], rows[-1], 1]
    for s in block:
        for t in block:
            assert moment(0, s ^ t) == (s == t)
            hot += 1
    for t in (0, 7, 60, 61):
        pivots += positive_pivots([[moment(t, a ^ b) for a in block] for b in block])
    return updates, hot, pivots


class OpaqueReader:
    def __init__(self, rng, bias_error=F(0)):
        self.rng = rng
        self.bias_error = bias_error
        self.tags = {}
        self.queries = []
        self.last = None

    def tag(self, mask):
        if mask not in self.tags:
            self.tags[mask] = self.rng.randrange(2)
        return self.tags[mask]

    @cache
    def probability(self, records, marked, weight):
        self.queries.append((records, marked, weight))
        adjusted = tuple((r, bit ^ self.tag(r)) for r, bit in records)
        p = exact_probability(adjusted, marked, weight)
        return 1-p if self.tag(marked) else p

    def draw(self, records, marked, weight, rng):
        p = self.probability(tuple(records), marked, weight)
        p = min(F(1), p + self.bias_error)
        result = int(rng.randrange(p.denominator) < p.numerator)
        self.last = p, result
        return result


def calibrated_draw(method, records, marked, reader, rng):
    exact = exact_probability(records, marked, WEIGHT)
    out = method(records, marked, reader.draw, rng, failure_bits=6)
    p, raw = reader.last
    corrected = 1-p if out ^ raw else p
    assert abs(corrected-exact) <= reader.bias_error
    return corrected


def named_forecasts(decorated, rng):
    printed, rows, labels = received_complete_cut(decorated, rng)
    tags = 1
    update = named_updates(rows, labels, tags)
    true = cut_expectation(rows, 60, labels, rows[-1])
    false = phase(tags & (1 << 60)) * cut_expectation(rows, 60, labels ^ tags, rows[-1])
    assert abs(true - false)/2 == BIAS**60
    records = tuple((r, (labels >> j) & 1) for j, r in enumerate(rows[:-1]))
    outputs = []
    for method in (corrected_prefix_bit, fixed_weight_corrected_prefix_bit):
        reader = OpaqueReader(rng)
        outputs.append(calibrated_draw(method, records, rows[-1], reader, rng))
        assert all(prob.bit_count() == 60 for _, prob, _ in reader.queries)
        if method is fixed_weight_corrected_prefix_bit:
            controls = reader.queries[:-1]
            assert all(w == WEIGHT and len(before) <= 62 and not dependencies([r for r, _ in before])
                       for before, _, w in controls)
            longest = max(controls, key=lambda test: len(test[0]))
            assert len(longest[0]) == 62
            synthetic = native_probe(*longest[:2], decorated, rng)
    assert outputs[0] == outputs[1] == (1-true)/2
    return printed, update, len(controls), synthetic, float(abs(true-false)/2)


def native_probe(records, marked, decorated, rng):
    scopes = [r for r, _ in records] + [marked]
    names = {site: j + len(scopes) + 1 for j, site in
             enumerate(sorted({v for r in scopes for v in indices(r)}))}
    clauses = []
    for j, r in enumerate(scopes):
        literals = [names[v] for v in indices(r)]
        literals[0] *= -1  # A zero high-bit target on a sixty-site star.
        for k in range(30):
            clauses.append((j+1 if k < 15 else -j-1, literals[2*k], literals[2*k+1]))
    _, _, blocks = print_native(clauses, decorated)
    hidden, renaming = transformed([row for block in blocks for row in block], rng)
    received, style, _ = recover_printed_junctions(hidden)
    assert style == decorated
    check = SignedFourChecks(received)
    pos = {v:j for j, v in enumerate(check.sites)}
    masks = [sum(1 << pos[abs(x)] for x in check.slots[p]) for p in check.pivots]
    target = odd_target(check.model.rows, check.pivots)
    assert len(masks) == 63 and dependencies(masks) == ((1 << 63)-1,)
    query = check.pivots.index(abs(renaming[len(scopes)]))
    prefix = [(r, (target >> j) & 1) for j, r in enumerate(masks) if j != query]
    p = exact_probability(prefix, masks[query], WEIGHT)
    assert abs(1-2*p) == BIAS**62
    return len(hidden), len(names)


def coupled_calls(rng):
    bundles = [((1 << 30)-1) << (30*j) for j in range(7)]
    first = [bundles[i] | bundles[j] for i,j in combinations(range(4), 2)]
    other = [bundles[i] | bundles[j] for i,j in combinations(range(4,7), 2)]
    tested = 0
    for trial in range(24):
        masks = other + first
        if trial % 2:
            masks.reverse()
        prior = tuple((r, rng.randrange(2)) for r in masks[:-1])
        mark = masks[-1]
        for method in (corrected_prefix_bit, fixed_weight_corrected_prefix_bit):
            reader = OpaqueReader(rng, bias_error=F(1, 1500))
            calibrated_draw(method, prior, mark, reader, rng)
            if method is corrected_prefix_bit:
                assert len(reader.queries[-1][0]) in (2,5)
            tested += 1
    only = (1 << 60)-1
    for label in (0, 1):
        calculated = OpaqueReader(rng)
        calibrated_draw(fixed_weight_corrected_prefix_bit, ((only, label),), only, calculated, rng)
        assert len(calculated.queries) == 1
    return tested


def resource_constants():
    assert sum(F(694, 1000)**j/factorial(j) for j in range(8)) > 2
    for c, delta, tail, error in ((7, F(14,1000), F(28,100), F(424,100000)),
                                  (12, F(18,1000), F(6,10), F(224,100000))):
        assert F(59522,2)*delta**2 - (1+c)*F(694,1000) > tail
        seen = F(1041, 1000*59522)
        assert (F(225,10000) - (delta+seen)/(1-seen) - F(1,10**9))/2 > error
    for length in range(2, 4097):
        # Exact Bernoulli lower bound, avoiding giant powers.
        assert 1-F(2*(length-1),4*length+1) > F(1,2)
    assert BIAS**62 > F(3,5)
    return 4095


if __name__ == "__main__":
    random = Random(620035)
    print("Subroster spectra, equal gauges and literal probability checks", integer_rosters(), flush=True)
    print("Circuit-temperature lower bounds", resource_constants())
    print("Calibrated dependent components with perturbed Bernoulli probabilities", coupled_calls(random))
    for decoration in (False, True):
        print("Original rows, updates/hot entries/positive pivots, fixed-weight probes, "
              "auxiliary printed rows/names and true-to-alternative error", named_forecasts(decoration, random),
              flush=True)
