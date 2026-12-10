"""Price and complete a hidden high-half report on identically signed SAT inputs."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from random import Random

from acquiring_merged_sat_words_from_damaged_quadratic_phases import MergedQuadraticReader
from check_hidden_fourier_columns_on_received_sat_formulas import dot
from check_returned_two_phase_words_on_received_sat_formulas import literal_check, old_probe, permuted, raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from correcting_damaged_quadratic_columns_in_projected_sat_words import DamagedColumnReader
from quantum_source_fingerprint import character, fwht
from received_projected_sat_words_on_hidden_and_large_fibers import ReceivedTwoAddressFormula, two_address_formula
from received_two_phase_sat_shift_formulas import paired_quadratic, permutation


class MergedFile(ReceivedTwoAddressFormula):
    def __init__(self, clauses, pattern):
        super().__init__(clauses)
        if self.width % 4 or pattern not in ('clean', 'clustered', 'dispersed'):
            raise ValueError('expected two equal even-width halves and a known sign filter')
        self.half = self.width // 2
        self.fiber = 1 << self.half
        self.pattern = pattern
        (self.translation, _), = self.core.base.sparse_row(True, 0).items()
        self.plane = {self.translation ^ j for j in (0, 3, 6, 5)}
        self.base_phase = cache(self._base_phase)

    def _base_phase(self, y):
        (slope, _), = self.core.base.sparse_row(True, y).items()
        shifted = permutation(slope, self.width, inverse=True)
        return paired_quadratic(shifted >> self.half, self.half)

    def first_bit(self, x, y):
        return dot(x, self.translation) ^ (dot(x, 3) & dot(x, 6)) ^ self.base_phase(y)

    def second_bit(self, u, v):
        if u not in self.plane:
            return 0
        relative = u ^ self.translation
        bit = paired_quadratic(v, self.width) ^ (relative == 5) ^ ((relative & 1) * self.relative)
        low = v & (self.fiber - 1)
        hit = (self.pattern == 'clustered' and low == 0) or (self.pattern == 'dispersed' and low == v >> self.half)
        return bit ^ ((relative & 1) and hit)

    def complete_report(self, report):
        parity, high = report
        return self.complete((parity, high | (high << self.half)))

    def reports(self, reader, rho, density, rng):
        masks = [1 << j for j in range(self.half, self.width)]
        return reader.merged_labels(masks, 0, lambda _: ([3], 0), rho, density, 4, rng)


def exact_law(read):
    """Contract the four real columns, including all actual noisy second signs."""
    n = 1 << read.width
    numerators = {}
    for u in read.plane:
        g = [sum((1 - 2 * read.first_bit(x, y)) * character(u, x) for x in range(8)) for y in range(n)]
        numerators[u] = fwht(c * (1 - 2 * read.second_bit(u, v)) for v, c in enumerate(fwht(g)))
    projected, refined = defaultdict(Fraction), defaultdict(Fraction)
    for b in range(n):
        for a in range(8):
            total = sum(coefs[b] * character(u, a) for u, coefs in numerators.items())
            probability = Fraction((n // 8) * total**2, (8 * n**2)**2)
            projected[dot(a, 3), b >> read.half] += probability
            refined[dot(a, 3), b] += probability
    assert sum(projected.values()) == 1
    if read.width == 8:
        g = [[1 - 2 * read.first_bit(x, y) for x in range(n)] for y in range(n)]
        d = [[1 - 2 * read.second_bit(u, v) for v in range(n)] for u in range(n)]
        direct = defaultdict(Fraction)
        for (a,b), amp in full_gate_amplitudes(g,d).items():
            direct[dot(a, 3), b] += amp**2
        assert direct == refined
    return projected, refined


def run_case(width, a, high, seed, *, inconsistent=False):
    fiber = 1 << (width // 2)
    b = high * (fiber + 1)
    clauses = permuted(two_address_formula(width, a, b, [(-1,2)], corrupt=inconsistent), seed)
    target = (dot(a,3), high)
    print('received',width,len(clauses),raw_digest(clauses),'fiber',fiber,flush=True)
    clean = MergedFile(clauses, 'clean')
    rho = Fraction(3,4)
    for pattern in ('clustered', 'dispersed'):
        read = MergedFile(clauses, pattern)
        assert read.relative == target[0]
        actual, points = exact_law(read)
        mass = actual[target]
        assert mass == (0 if pattern == 'clustered' else Fraction((fiber-1)**2, fiber**2))
        assert max(points.values()) <= Fraction(1, fiber)
        signed_differences = sum(read.second_bit(u,v) != clean.second_bit(u,v)
                                 for u in read.plane for v in range(1 << width))
        assert signed_differences == 2 * fiber
        density = Fraction(1,2) if pattern == 'clustered' else Fraction(1,2*fiber)
        observed = max(actual, key=actual.get)
        observed_cost, observed_word = read.complete_report(observed)
        assert observed_cost == literal_check(clauses, observed_word)
        print(pattern, 'true', mass, 'strongest', observed, actual[observed], 'cost', observed_cost,
              'maximum point', max(points.values()),'changed entries',signed_differences,flush=True)
        if pattern == 'clustered':
            assert observed == (target[0] ^ 1, high) and observed_cost > 0
            continue
        reader = MergedQuadraticReader(width, read.first_bit, read.second_bit, Fraction(1, fiber))
        reports = read.reports(reader, rho, density, Random(80891))
        assert observed == target and target in reports and set(reader.columns) == read.plane
        losses = {}
        for report in reports:
            loss, word = read.complete_report(report)
            assert loss == literal_check(clauses, word)
            losses[report] = loss
        assert losses[target] == min(losses.values()) == int(inconsistent)
        incumbent = old_probe(read.core.base)
        _, direct = read.core.complete(incumbent)
        assert literal_check(clauses, direct) == int(inconsistent)
        old_error = 2 * Fraction(1,fiber) * (1 - Fraction(1,fiber))
        old = DamagedColumnReader(width, read.first_bit, read.second_bit, Fraction(1,fiber))
        try:
            old.coarsened_labels(lambda _: ([3],0), lambda j: j >> read.half, fiber, rho, old_error,
                                 4, 0, Random(80891))
        except ValueError as exc:
            assert 'perpendicular error' in str(exc)
        else:
            raise AssertionError('old point-refining bound unexpectedly met')
        print('forward reports',sorted(losses.items()),'structural',int(inconsistent),
              'verified word length',len(direct)-1,dict(reader.reads),dict(reader.tables.reads),flush=True)


def large_quotient():
    """A succinct forward instance larger than the exact Walsh fallback in both directions."""
    width, half = 64, 32
    hidden_column = 0xB64A73182F59D019
    hidden_high = 0xA31C4F87
    # Evaluate the quadratic via the even bits of adjacent pairs.
    even = 0x5555555555555555
    def quadratic(x):
        return (x & (x >> 1) & even).bit_count() % 2
    def first(x, y):
        return dot(hidden_column, x) ^ quadratic((y >> half) ^ hidden_high)
    def second(u, v):
        return quadratic(v) if u == hidden_column else 0
    reader = MergedQuadraticReader(width, first, second, 0)
    report = reader.merged_labels([1 << j for j in range(half, width)], 0, lambda _: ([], 0),
                                  1, 0, 1, Random(92933))
    assert report == {(0, hidden_high)}
    probes = reader.reads['singleton first-sign probes'] + reader.tables.reads['first entries']
    assert 0 < probes + reader.tables.reads['second entries'] < (1 << half) // 100
    print('64-bit oracle, hidden fiber',1 << half,'decoded',hex(hidden_high),'first probes',probes,
          'second probes',reader.tables.reads['second entries'],'slices',reader.reads['random affine slices'],
          flush=True)


if __name__ == '__main__':
    run_case(8, 158, 7, 521489)
    run_case(12, 2935, 51, 649352)
    run_case(8, 157, 12, 521918, inconsistent=True)
    large_quotient()
