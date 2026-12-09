"""Compare nonlinear first rows to the point-slope decoder on the very same numbered SAT file."""
from collections import Counter
from fractions import Fraction
from functools import cache
from random import Random

from check_returned_two_phase_words_on_received_sat_formulas import literal_check, old_probe, permuted, raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from finding_hidden_fourier_columns_in_projected_sat_words import HiddenColumnReader
from forward_projected_words_after_two_sat_phase_tables import ForwardProjectedRows, image
from quantum_source_fingerprint import fwht
from reading_projected_phase_words_with_quadratic_collision_rows import ExceptionalProjectedReader
from received_projected_sat_words_on_hidden_and_large_fibers import (
    ReceivedProjectedFormula, ReceivedTwoAddressFormula, projected_formula, two_address_formula,
)
from received_two_phase_sat_shift_formulas import paired_quadratic, permutation


def dot(x, y):
    return (x & y).bit_count() % 2


class HiddenPlaneFile(ReceivedTwoAddressFormula):
    def __init__(self, clauses):
        super().__init__(clauses)
        (self.translation, _), = self.core.base.sparse_row(True, 0).items()
        self.plane = {self.translation ^ offset for offset in (0, 3, 6, 5)}

    def first_bit(self, x, y):
        w = dot(x, 3) ^ self.relative
        r = dot(x ^ self.exposed, 6)
        return super().first_bit(x, y) ^ dot(x, self.translation) ^ (w & r)

    def second_bit(self, u, v):
        if u in self.plane:
            return paired_quadratic(v, self.width) ^ ((u & 1) * self.offset)
        return 0


class MovingPlaneFile(ReceivedProjectedFormula):
    def __init__(self, clauses):
        super().__init__(clauses)
        (s, _), = self.core.base.sparse_row(True, 0).items()
        self.shift = permutation(s, self.width, inverse=True)
        self.source_sign = cache(lambda t: self.core.base.first_bit(0, permutation(t, self.width, inverse=True) ^ self.shift))
        self.left, self.right = self.source_sign(3), self.source_sign(6)

    def first_bit(self, x, y):
        u = y ^ self.shift
        return dot(u, x) ^ self.source_sign(u) ^ ((dot(x, 3) ^ self.left) & (dot(x, 6) ^ self.right))

    def second_bit(self, u, v):
        diagonal = (u ^ (u >> self.half)) & self.half_mask
        return dot(u, v) ^ paired_quadratic(diagonal, self.half)


def literal_returns(read, labels, target, damaged):
    assert target in labels
    out = {}
    for label in sorted(labels):
        score, word = read.complete(label)
        assert score == literal_check(read.clauses, word)
        if label == target:
            assert score == int(damaged)
        else:
            assert score > 0
        out[label] = score
    parsed = old_probe(read.core.base)
    _, incumbent = read.core.complete(parsed)
    assert len(incumbent) - 1 == max(abs(v) for c in read.clauses for v in c)
    assert literal_check(read.clauses, incumbent) == int(damaged)
    return out, len(incumbent) - 1


def table(read):
    n = 1 << read.width
    g = [[1 - 2 * read.first_bit(x, y) for x in range(n)] for y in range(n)]
    d = [[1 - 2 * read.second_bit(u, v) for v in range(n)] for u in range(n)]
    return g, d


def projected_mass(output, projection, target):
    z, b = target
    rows, offset = projection(b)
    return sum(v * v for (a, bb), v in output.items() if bb == b and image(a, rows) ^ offset == z)


def fixed_case(width, a, b, kernel, seed, *, exhaustive=False, damaged=False):
    raw = permuted(two_address_formula(width, a, b, kernel, corrupt=damaged), seed)
    read = HiddenPlaneFile(raw)
    reader = HiddenColumnReader(width, read.first_bit, read.second_bit)
    labels = reader.labels(read.projection, Fraction(1,2), 4, 0, Random(4199))
    assert set(reader.columns) == read.plane and reader.reads['paired first-row trials']
    target = (dot(a, 3), b)
    scores, variables = literal_returns(read, labels, target, damaged)
    # Even give the old point-slope/exceptional reader the full true set of exceptional addresses.
    previous = ForwardProjectedRows(width, read.first_bit, read.second_bit)
    old = ExceptionalProjectedReader(previous, sorted(read.plane), all_exceptional=True)
    old_labels = old.labels(read.projection, Fraction(1,2), Fraction(1,8), Fraction(1,8),
                            Fraction(1,8), Random(21705))
    assert not old_labels and all(u not in read.plane for u, _ in previous.first.values())
    if exhaustive:
        g, d = table(read)
        n = len(g)
        marginals, mean_coefficients = Counter(), Counter()
        for row in g:
            coef = fwht(row)
            assert {u for u, val in enumerate(coef) if val} == read.plane
            for u in read.plane:
                assert abs(coef[u]) == n // 2
                marginals[u] += Fraction(coef[u]**2, n**3)
                mean_coefficients[u] += Fraction(coef[u], n**2)
        assert set(marginals.values()) == {Fraction(1,4)}
        crossed = {u: value**2 for u, value in mean_coefficients.items()}
        assert max(crossed.values()) < Fraction(1,32)
        print('same-y/crossed-y masses', sorted(marginals.values()), sorted(crossed.values()), flush=True)
        result = full_gate_amplitudes(g, d)
        assert projected_mass(result, read.projection, target) == Fraction(1,2)
        assert max(v*v for v in result.values()) == Fraction(1,n)
        stale = [[(-value if u & 1 else value) for value in row] for u, row in enumerate(d)]
        wrong = full_gate_amplitudes(g, stale)
        if sum(read._row(y)[0] == 3 for y in range(n)) == n // 2:
            assert projected_mass(wrong, read.projection, target) == 0
            assert projected_mass(wrong, read.projection, (target[0] ^ 1, b)) == Fraction(1,2)
        surrogate = [[sign * (1 - 2 * dot(x, u)) for x in range(n)]
                     for u, sign in (previous.forward(y) for y in range(n))]
        fake = full_gate_amplitudes(surrogate, d)
        assert all(sum(v*v for (_, bb), v in fake.items() if bb == j) == Fraction(1,n) for j in range(n))
    print('hidden plane', width, 'clauses/variables', len(raw), variables, 'sha256', raw_digest(raw),
          'found', reader.columns, 'forward old', len(old_labels), 'verified', len(scores),
          'winner', scores[target], 'incumbent', int(damaged), dict(reader.reads), dict(reader.tables.reads), flush=True)


def moving_case():
    width, a, b = 8, 185, 154
    raw = permuted(projected_formula(width, a, b, [(-1,)]), 418672)
    read = MovingPlaneFile(raw)
    reader = HiddenColumnReader(width, read.first_bit, read.second_bit)
    labels = reader.labels(read.projection, Fraction(1,4), 0, 4, Random(78941))
    target = (image(a, read.projection(b)[0]), b)
    scores, variables = literal_returns(read, labels, target, False)
    g, d = table(read)
    n = len(g)
    columns = Counter()
    for row in g:
        indices = [j for j, v in enumerate(fwht(row)) if v]
        assert len(indices) == 4
        columns.update(indices)
    assert set(columns.values()) == {4} and len(columns) == n
    full = full_gate_amplitudes(g, d)
    assert projected_mass(full, read.projection, target) == Fraction(1,4)
    assert max(v*v for v in full.values()) == Fraction(1, 4 << read.half)
    assert reader.reads['exact bounded-size high-rank lists'] == 4
    print('moving columns', width, len(raw), variables, raw_digest(raw), 'labels', sorted(scores.items()),
          'mass', Fraction(1,4), 'point maximum', Fraction(1, 4 << read.half), dict(reader.reads), flush=True)


class MixedColumnFile(HiddenPlaneFile):
    def __init__(self, clauses):
        super().__init__(clauses)
        self.shift = permutation(self.translation, self.width, inverse=True)
        self.source_sign = cache(lambda t: self.core.base.first_bit(0, permutation(t, self.width, inverse=True) ^ self.shift))

    def first_bit(self, x, y):
        if y & 7 == 0:
            return super().first_bit(x, y)
        u = y ^ self.shift
        return dot(u, x) ^ self.source_sign(u)

    def second_bit(self, u, v):
        if u in self.plane:
            return super().second_bit(u, v)
        return dot(u, v)


def mixed_case():
    width, a, b = 8, 158, 115
    raw = permuted(two_address_formula(width, a, b, [(-1, 2)]), 392819)
    read = MixedColumnFile(raw)
    units = [1 << i for i in range(width)]
    reader = HiddenColumnReader(width, read.first_bit, read.second_bit)
    projection = lambda _: (units, 0)
    labels = reader.labels(projection, Fraction(1, 2), 4, 1, Random(81379))
    assert (a, b) in labels and reader.reads['exact bounded-size high-rank lists']
    scored = {}
    for label in labels:
        loss, word = read.core.complete(label)
        literal = literal_check(raw, word)
        assert (literal == 0) == (label == (a, b)) and loss <= literal
        scored[label] = literal
    g, d = table(read)
    n = len(g)
    incidence = Counter()
    for row in g:
        incidence.update(u for u, v in enumerate(fwht(row)) if v)
    assert all(incidence[u] >= n // 8 for u in read.plane)
    assert max(count for u, count in incidence.items() if u not in read.plane) == 1
    full = full_gate_amplitudes(g, d)
    assert full[a, b]**2 > Fraction(1,2)
    # Isolate the exact exceptional amplitude and its interference with the ordinary one.
    md = [([-v for v in row] if u in read.plane else row) for u, row in enumerate(d)]
    rival = full_gate_amplitudes(g, md)
    regular, quadratic = (full[a,b] + rival[a,b])/2, (full[a,b] - rival[a,b])/2
    assert regular and quadratic and (regular + quadratic)**2 != regular**2 + quadratic**2
    parsed = old_probe(read.core.base)
    _, primary = read.core.complete(parsed)
    assert parsed == (a,b) and literal_check(raw, primary) == 0
    print('mixed high rank', len(raw), raw_digest(raw), 'ordinary/exceptional amplitudes', regular, quadratic,
          'true probability', full[a,b]**2, 'changed sign', rival[a,b]**2, 'labels', sorted(scored.items()),
          'incumbent zero', dict(reader.reads), flush=True)


if __name__ == '__main__':
    fixed_case(6, 45, 37, [(-1,)], 52789, exhaustive=True)
    fixed_case(8, 158, 115, [(-1, 2)], 53863)
    fixed_case(6, 45, 37, [(-1,)], 69406, damaged=True)
    fixed_case(12, 2935, 3582, [(-1, 2), (-3, 4)], 90213)
    moving_case()
    mixed_case()
