"""Exact channel comparisons and endpoint-read physical controls for passive transcript access."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random
from unittest.mock import patch

import passive_reports_of_noisy_physical_witness_parities as channels
from check_matching_energy_queries_on_sibling_restrictions import sat, satisfies
from check_physical_gibbs_categories_in_the_endpoint_names import xor_options
from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from mask_only_estimates_for_sparse_physical_checks import digit_intervals
from physical_gibbs_categories_in_the_endpoint_names import (
    binary_endpoint_probes, fixed_category_cuts, freeze_signs, join_categories, read_endpoint_word,
)
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def dot(x, w):
    return (x & w).bit_count() % 2


def bit_mass(p, bit):
    return p if bit else 1-p


class Tape:
    """Fix public directions and flip outcomes; price every private coin used by the real simulator."""

    def __init__(self, bits, choices, flips=()):
        self.bits = iter(bits)
        self.choices = iter(choices)
        self.flips = iter(flips)
        self.mass = F(1)

    def getrandbits(self, width):
        value = next(self.bits)
        assert 0 <= value < 1 << width
        return value

    def randrange(self, stop):
        value = next(self.choices)
        assert 0 <= value < stop
        return value

    def coin(self, p):
        bit = next(self.flips)
        self.mass *= bit_mass(p, bit)
        return bit

    def exhausted(self):
        assert not any(tuple(stream) for stream in (self.bits, self.choices, self.flips))


def all_bursts():
    atoms = optimal_events = 0
    for p in map(F, ('1/10', '1/4', '1/3', '49/100')):
        for m in range(1, 9):
            unanimous, cleaner = channels.burst_parameters(p, m)
            likelihoods = []
            for pattern in range(1 << m):
                ones = pattern.bit_count()
                left = p**ones * (1-p)**(m-ones)
                right = p**(m-ones) * (1-p)**ones
                canonical, orientation_error = channels.burst_orbit(p, m, pattern)
                noise = channels.extra_noise(cleaner, orientation_error)
                assert 0 <= noise <= F(1, 2)
                orientation = cleaner*(1-noise) + (1-cleaner)*noise
                for secret in (0, 1):
                    expected = (left, right)[secret]
                    flip = secret ^ (pattern != canonical)
                    assert (left+right)*bit_mass(orientation, flip) == expected
                    atoms += 1
                likelihoods.append(left/right)
            assert max(likelihoods) == (1-cleaner)/cleaner
            assert unanimous*(1-cleaner) == (1-p)**m and unanimous*cleaner == p**m
            optimal_events += 1
    return atoms, optimal_events


def pair_laws():
    n, p = 2, F(1, 4)
    numerical = (F(2, 9), F(3, 7), F(8, 13))
    _, cleaner = channels.burst_parameters(p, 2)
    size = 1 << (n+1)
    retention = mistakes = raw_mistakes = guarded_mistakes = F(0)
    tables = paths = 0
    with patch.object(channels, 'coin', Tape.coin):
        for word, row, test, active in product(range(1 << n), range(size), range(size), (0, 1)):
            full_word = word | (1 << n)
            other = row ^ (test if active else 0)
            sign, offset = 1+(row % 2), test % 3
            truth = (dot(row, full_word), dot(other, full_word))
            law = Counter()
            inputs = (row, other) if active else (row,)
            for errors in product((0, 1), repeat=len(inputs)):
                samples = [(x % (1 << n), dot(x, word) ^ e) for x, e in zip(inputs, errors)]
                prior = prod(bit_mass(cleaner, e) for e in errors)
                for flips in product((0, 1), repeat=2 if active else 3):
                    public = (row >> n, active, (other >> n) if active else test)
                    tape = Tape(public, (sign-1, offset), flips)
                    source = iter(samples)
                    pair, a, b = channels.two_reports(n, source.__next__, p, numerical, tape)
                    tape.exhausted()
                    assert tuple(source) == () and (pair.row, pair.test, pair.second_row) == (row, test, other)
                    labels = tuple(channels.observed_bit(numerical, sign, offset, value) for value in (a, b))
                    mass = prior*tape.mass
                    law[labels] += mass
                    kept = channels.agreeing_example(n, pair, a, b, numerical)
                    if kept is not None:
                        u, y = kept
                        retention += mass
                        mistakes += mass*(y != dot(u, word))
                    raw_error = ((a != b) != (truth[0] != truth[1]))
                    raw_mistakes += mass*raw_error
                    guarded_mistakes += active*mass*raw_error
                    informative = channels.informative_difference(n, pair, int(a != b))
                    if active:
                        assert informative == (test % (1 << n), int(a != b) ^ (test >> n))
                    else:
                        assert informative is None
                    paths += 1
            for x, y in product((0, 1), repeat=2):
                assert law[x, y] == bit_mass(p, x ^ truth[0])*bit_mass(p, y ^ truth[1])
            tables += 1
    assert retention/tables == F(5, 16) and mistakes/retention == cleaner == F(1, 10)
    assert raw_mistakes/tables == F(3, 8) and guarded_mistakes/tables == F(3, 16)
    return tables, paths


def fixture(decorated):
    options = xor_options((1, 2, 3))
    sheet = freeze_signs(options[0], (options,), {1}, 2)
    family, body = join_categories(sheet, sheet)
    choices = ((0, 0), (0, 1), (1, 1))
    prints = tuple(family.native(bits, decorated) for bits in choices)
    true_bits = binary_endpoint_probes(family, decorated)
    memberships = []
    old_rows = len(family.source((0, 0)))
    for native, bits in zip(prints, choices):
        word = read_endpoint_word(native.row, true_bits)
        assert tuple((word >> j) & 1 for j in range(2)) == bits
        memberships.append(word.bit_count())
    assert memberships == [0, 1, 2]
    native = prints[0]
    gates, positives, rows = len(native.invert), sum(native.invert), native.rows
    cuts = fixed_category_cuts(native, old_rows, body)
    levels = tuple((lo+hi)/2 for lo, hi in digit_intervals(rows, gates, positives))
    for j, native in enumerate(prints):
        assert native.invert == prints[0].invert and native.rows == rows
        assert tuple(levels[j] >= cut for cut in cuts) == (j >= 1, j >= 2)
        optimum = F(body*(0, 97, 128)[j], 128*8)
        edit = rows >> 32
        low = (4*gates+2*optimum-edit)/rows
        high = (4*gates+2*optimum+7*edit+2*(old_rows+4*optimum/3)/369+F(old_rows, 1 << 65))/rows
        assert all(abs(levels[j]-x) <= ACCURACY for x in (low, high))
        assert all(levels[k]+ACCURACY < low or levels[k]-ACCURACY > high for k in range(3) if k != j)
    return rows, levels, dict(zip(choices, memberships))


def physical_reports():
    hosts = [fixture(dec) for dec in (False, True)]
    measured = direct = 0
    good = F(0)
    old_witnesses = []
    for word in range(8):
        old_bits = tuple((word >> j) & 1 for j in range(3))
        formula = tuple(c for c in CORNERS if satisfies((c,), old_bits))
        assert [v for v in product((0, 1), repeat=3) if satisfies(formula, v)] == [old_bits]
        printed = {}
        for row, sign, offset in product(range(16), (1, 2), range(3)):
            predicates = recoded_predicates(formula, 3, (row,), (sign,), offset)
            choices = tuple(int(not sat(system)) for system in predicates)
            correct = dot(row, word | 8)
            printed[row, sign, offset] = hosts[0][2][choices]
            for _, levels, lookup in hosts:
                assert lookup[choices] == (offset+sign*correct) % 3
                for error in (0, 1):
                    sample = row % 8, dot(row, word) ^ error
                    tape = Tape((row >> 3,), (sign-1, offset))
                    x, r, b, value = channels.one_report(3, lambda: sample, levels, tape)
                    tape.exhausted()
                    assert (value != levels[lookup[choices]]) == error
                    bit = channels.observed_bit(levels, r, b, value)
                    assert channels.original_example(3, x, bit) == sample
                    measured += 1
        sat.cache_clear()
        for row, test, active, sign, offset in product(range(16), range(16), (0, 1), (1, 2), range(3)):
            other = row ^ (test if active else 0)
            actual = printed[row, sign, offset] != printed[other, sign, offset]
            assert actual == active*dot(test, word | 8)
            for error in (0, 1):
                sample = test % 8, dot(test, word) ^ error
                tape = Tape((test >> 3, row, active), (sign-1, offset))
                pair, report = channels.guarded_report(3, lambda: sample, tape)
                tape.exhausted()
                assert pair.second_row == other
                assert channels.informative_difference(3, pair, report) == (sample if active else None)
                good += bit_mass(F(1, 4), error)*(report == actual)
            direct += 1
        clean = [(x, printed[x, 1, 0]) for x in range(8)]
        assert channels.unique_linear_word(3, clean) == word
        rng = Random(31617+word)
        def chosen(test):
            x, a = rng.randrange(16), rng.randrange(2)
            r, b = 1+rng.randrange(2), rng.randrange(3)
            truth = printed[x, r, b] != printed[x ^ (test if a else 0), r, b]
            return a, int(truth) ^ (a*channels.coin(rng, F(1, 4)))
        recovered = channels.chosen_guarded_word(3, chosen, 193)
        assert recovered == word and satisfies(formula, tuple((recovered >> j) & 1 for j in range(3)))
        old_witnesses.append(recovered)
    assert good/direct == F(7, 8)
    return [host[0] for host in hosts], measured, direct, old_witnesses


def statistical_controls():
    rng = Random(208731)
    n, secret, p, copies = 28, rng.getrandbits(28), F(1, 4), 121
    paired = []
    for _ in range(n+12):
        u = rng.getrandbits(n)
        bit = dot(u, secret)
        pattern = sum((bit ^ channels.coin(rng, p)) << i for i in range(copies))
        paired.append((u, pattern, copies))
    assert channels.solve_direction_bursts(n, paired) == secret
    for candidate in (secret, secret ^ 1, secret ^ 3, secret ^ 129):
        holdout = []
        for _ in range(768):
            u = rng.getrandbits(n)
            holdout.append((u, dot(u, secret) ^ channels.coin(rng, p)))
        assert channels.screen_candidate(candidate, p, holdout) == (candidate == secret)
    n, budget, limit = 256, 1024, 12
    covered = sum(comb(budget, j) for j in range(1, limit+1))
    assert F(covered, 1 << n) < F(1, 1 << 160)
    # A member of every pair of complementary noise tapes has positive mass for both hidden secrets.
    tables = [[prod(bit_mass(p, dot(u, z) ^ (y >> i & 1)) for i, u in enumerate((1, 2, 3, 1, 5)))
               for y in range(32)] for z in range(8)]
    assert all(min(t) > 0 and sum(t) == 1 for t in tables)
    return len(paired), copies, -((1 << n)//covered).bit_length()+1, sum(map(len, tables))


def basis_limits():
    p = F(1, 4)
    transcripts = 0
    for basis, copies in (((3, 1), 1), ((3, 1), 4), ((3, 5, 7), 3)):
        n = len(basis)
        length = n*copies
        images = [sum(dot(row, z)*(((1 << copies)-1) << (i*copies)) for i, row in enumerate(basis))
                  for z in range(1 << n)]
        assert len(set(images)) == (1 << n)
        total = F(0)
        for y in range(1 << length):
            mismatch = min((image ^ y).bit_count() for image in images)
            total += p**mismatch * (1-p)**(length-mismatch)
            transcripts += 1
        assert total/(1 << n) == channels.basis_word_success(n, copies, p)
    thresholds = ((8, 9), (128, 27), (1024, 39))
    for n, m in thresholds:
        assert channels.basis_word_success(n, m-1, p) < F(2, 3) <= channels.basis_word_success(n, m, p)
    return transcripts, thresholds


if __name__ == '__main__':
    print('Secret-conditional burst atoms and sharp event bounds', all_bursts(), flush=True)
    print('Complete two-number laws and priced simulator paths', pair_laws(), flush=True)
    print('Physical row counts, numerical replies, paired checks, verified words', physical_reports(), flush=True)
    print('Random directions, readings per direction, union-bound exponent, positive likelihoods',
          statistical_controls(), flush=True)
    print('Independent-basis maximum-likelihood transcripts and first 2/3 budgets', basis_limits(), flush=True)
