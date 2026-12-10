"""Verify true (damaged) phase-table probabilities, recovered SAT words, and quadratic list limits."""
from fractions import Fraction
from random import Random

from check_hidden_fourier_columns_on_received_sat_formulas import HiddenPlaneFile, dot, literal_returns
from check_returned_two_phase_words_on_received_sat_formulas import literal_check, permuted, raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from correcting_damaged_quadratic_columns_in_projected_sat_words import (
    CorruptedQuadraticFits, DamagedColumnReader, interpolating_points, lift_restrictions, quadratic_list,
)
from finding_hidden_fourier_columns_in_projected_sat_words import HiddenColumnReader
from quantum_source_fingerprint import character, fwht
from reading_projected_phase_words_with_quadratic_collision_rows import QuadraticRow
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula
from received_two_phase_sat_shift_formulas import paired_quadratic
from ternary_stars_binary_gauss import binary_phase


class DamagedPlaneFile(HiddenPlaneFile):
    def __init__(self, clauses, ambiguous, common_zero):
        super().__init__(clauses)
        self.common_zero = common_zero
        self.ambiguous = ambiguous
        self.root = min(self.plane)

    def noisy(self, u, v):
        if u not in self.plane:
            return 0
        if v.bit_count() <= 2:
            return 0 if self.common_zero else (u & 1) * self.offset
        return self.second_bit(u, v) ^ (self.ambiguous and u == self.root and v & 13 == 13)


def sector(read, target, second):
    """Exact integer contraction at the reported b on the four actual first columns."""
    n = 1 << read.width
    z, b = target
    numerators = {}
    for u in read.plane:
        spectrum = fwht(1 - 2 * second(u, v) for v in range(n))
        # All x dependence beyond the first three positions is the common character of the plane.
        first = [sum((1 - 2 * read.first_bit(x, y)) * character(u, x) for x in range(8)) for y in range(n)]
        assert all(abs(val) == 4 for val in first)
        numerators[u] = sum(g * spectrum[y ^ b] for y, g in enumerate(first))
    return Fraction(sum(sum(num * character(u, a) for u, num in numerators.items())**2
                        for a in range(n) if dot(3, a) ^ read.offset == z), (8 * n**2)**2)


def received(width, a, b, kernel, seed, *, ambiguous=False, damaged=False, return_words=True, common_zero=False):
    raw = permuted(two_address_formula(width, a, b, kernel, corrupt=damaged), seed)
    read = DamagedPlaneFile(raw, ambiguous, common_zero)
    target = (dot(a, 3), b)
    n = 1 << width
    errors = {u: sum(read.noisy(u,v) != read.second_bit(u,v) for v in range(n)) for u in read.plane}
    residual = sum(Fraction(e, n) * (1 - Fraction(e, n)) for e in errors.values())  # four equal masses 1/4
    rho = Fraction(1,3) if ambiguous else Fraction(2,5)
    real = sector(read, target, read.noisy)
    ideal = sector(read, target, read.second_bit)
    print('measured true',width,ambiguous,errors,residual,real,ideal,flush=True)
    assert ideal == Fraction(1,2)
    if not return_words:
        return real, residual
    assert real > rho > residual
    radius = Fraction(3,16) if ambiguous else Fraction(1,32)
    assert max(Fraction(e,n) for e in errors.values()) <= radius
    reader = DamagedColumnReader(width, read.first_bit, read.noisy, radius)
    labels = reader.true_labels(read.projection, rho, residual, 4, 0, Random(52664))
    scores, variables = literal_returns(read, labels, target, damaged)
    old = HiddenColumnReader(width, read.first_bit, read.noisy)
    stale = old.labels(read.projection, rho, 4, 0, Random(52664))
    assert not stale and set(old.columns) == set(reader.columns) == read.plane
    true_terms = {u: frozenset(QuadraticRow(width, lambda v: read.second_bit(u,v)).terms) for u in read.plane}
    for u, found in zip(reader.columns, reader.fits.last, strict=True):
        assert true_terms[u] in found
    print('damaged received', width, 'ambiguous', ambiguous, 'sha256', raw_digest(raw),
          len(raw), variables, 'returned', len(labels), 'cost', scores[target], 'direct', int(damaged),
          'old labels',len(stale),'surviving quadratic counts',list(map(len, reader.fits.last)),
          dict(reader.reads),dict(reader.tables.reads),flush=True)


def extremes():
    for width in (4, 6, 8, 10):
        n = 1 << width
        base = lambda x: paired_quadratic(x, width)
        roots = set()
        for mask in range(4,n,4):
            def shear(x):
                return base(x) ^ ((x & 1) * dot(x,mask))
            roots.add(frozenset(QuadraticRow(width,shear).terms))
            assert sum(shear(x) != base(x) for x in range(n)) == n//4
        assert len(roots) == n//4-1
    width = 4
    bit = lambda x: paired_quadratic(x, width) ^ (x & 13 == 13)
    result = CorruptedQuadraticFits(Fraction(1,8))(width, bit, Fraction(1,100), Random(1))
    truth = frozenset(QuadraticRow(width,lambda x: paired_quadratic(x,width)).terms)
    assert {truth,truth ^ {5}} <= {frozenset(row.terms) for row in result}
    # Compare the full finite list with literal enumeration of every quadratic at this radius.
    masks = interpolating_points(width)
    words = set()
    received_bits = sum(bit(x) << x for x in range(1<<width))
    for choice in range(1<<len(masks)):
        terms = {v for j,v in enumerate(masks) if choice >> j & 1}
        code = sum(binary_phase(terms,x) << x for x in range(1<<width))
        if (code ^ received_bits).bit_count() <= 2:
            words.add(code)
    assert words == quadratic_list(received_bits,width,Fraction(1,8))
    probes = []
    def recorded(x):
        probes.append(x)
        return paired_quadratic(x, width)
    near_eighth = Fraction(1, 8) - Fraction(1, 2**80)
    near = CorruptedQuadraticFits(near_eighth)(width, recorded, Fraction(1,100), Random(23))
    assert probes == list(range(1 << width)) and [frozenset(r.terms) for r in near] == [truth]
    print('midpoint list',len(words),'nonsingular',len(result),'exact quarter shears', [3,15,63,255],
          'near-eighth forward entries',len(probes),flush=True)



def local_cosets():
    width = 8
    base = lambda x: paired_quadratic(x, width)
    noisy = lambda x: base(x) ^ (x & 13 == 13)
    true = frozenset(QuadraticRow(width, base).terms)
    good = [173 ^ i for i in range(32)]
    bad = [13 ^ (i << 4) for i in range(16)]
    first = lift_restrictions(width, noisy, good, Fraction(7,32))
    second = lift_restrictions(width, noisy, bad, Fraction(7,32))
    assert {true, true ^ {5}} <= first and true not in second
    cases = 0
    masks = interpolating_points(3)
    codebook = {sum(binary_phase({v for j,v in enumerate(masks) if choice >> j & 1}, x) << x
                    for x in range(8)) for choice in range(1 << len(masks))}
    for value in range(256):
        for budget in (0,1):
            want = {c for c in codebook if (c ^ value).bit_count() <= budget}
            assert want == quadratic_list(value, 3, Fraction(budget,8))
            cases += 1
    print('affine restriction fits',len(first),len(second),'on 32 and 16 addresses; exhaustive lists',cases,flush=True)

def whole_law():
    width = 6
    n = 1 << width
    plane = {0,3,6,5}
    d = [[1-2*(paired_quadratic(v,width) ^ (u==5)) for v in range(n)] for u in range(n)]
    for omitted in (2, 4, 6):
        fiber = 1 << omitted
        g = [[1 - 2 * ((dot(x,3) * dot(x,6)) ^ paired_quadratic(y >> omitted, width - omitted))
              for x in range(n)] for y in range(n)]
        changed = [row.copy() for row in d]
        for u in plane:
            if u & 1:
                for v in range(0, n, fiber):
                    changed[u][v] *= -1
        errors = sum(d[u][v] != changed[u][v] for u in plane for v in range(n))
        assert Fraction(errors, 4 * n) == Fraction(1, 2 * fiber)
        for bit, signs in enumerate((d, changed)):
            amplitudes = full_gate_amplitudes(g, signs)
            masses = {(a,b): value**2 for (a,b), value in amplitudes.items() if value}
            assert sum(masses.values()) == 1 and len(masses) == n * fiber // 4
            assert {(dot(a, 3), b >> omitted) for a,b in masses} == {(bit, 0)}
            assert all(sum(masses.get((a,b), 0) for a in range(n)) == Fraction(1, fiber)
                       for b in range(fiber))
        print('disjoint observed laws',omitted,'omitted bits, second atoms',fiber,
              'weighted corruption',Fraction(1, 2 * fiber),flush=True)


def affine_fiber_norm_control():
    rng = Random(1403)
    cases = 0
    for width in range(2, 8):
        size = 1 << width
        for dimension in range(1, width):
            for _ in range(5):
                directions = []
                space = {0}
                while len(directions) < dimension:
                    step = rng.randrange(1, size)
                    if step not in space:
                        directions.append(step)
                        space |= {v ^ step for v in space}
                offset = rng.randrange(size)
                fiber = [offset ^ v for v in space]
                errors = rng.sample(range(size), size // 4)
                coset = {v: tuple(dot(v, step) for step in directions) for v in errors}
                blocks = {}
                for v in errors:
                    blocks.setdefault(coset[v], []).append(v)
                for v in errors:
                    for w in errors:
                        gram = sum(character(b, v ^ w) for b in fiber)
                        block = len(fiber) * character(offset, v ^ w) if coset[v] == coset[w] else 0
                        assert gram == block
                largest = max(blocks.values(), key=len)
                image = [sum(character(offset ^ b, v) for v in largest) for b in fiber]
                attained = Fraction(sum(y * y for y in image), size * len(largest))
                assert attained == Fraction(len(fiber) * len(largest), size)
                cases += 1

    fiber = range(4)
    norms = []
    for errors in (range(0, 64, 4), range(16)):
        blocks = [[v for v in errors if v % 4 == t] for t in fiber]
        largest = max(blocks, key=len)
        image = [sum(character(b, v) for v in largest) for b in fiber]
        norms.append(Fraction(sum(y * y for y in image), 64 * len(largest)))
    assert cases == 105 and norms == [1, Fraction(1, 4)]
    print('affine fiber norm', cases, 'Gram matrices and attaining vectors, equal-size errors', norms, flush=True)


def received_coarsening():
    raw = permuted(two_address_formula(8, 158, 115, [(-1,2)]), 417832)
    read = DamagedPlaneFile(raw, True, False)
    target = (dot(158, 3), 115)
    residual = Fraction(171, 1024)
    rho = Fraction(7, 20)
    assert sector(read, target, read.noisy) > rho and rho / 2 > residual
    reader = DamagedColumnReader(8, read.first_bit, read.noisy, Fraction(3,16))
    reports = reader.coarsened_labels(read.projection, lambda b: b >> 1, 2, rho, residual,
                                      4, 0, Random(52664))
    winners = []
    for z, high in sorted(reports):
        for low in range(2):
            b = 2 * high + low
            loss, word = read.complete((z,b))
            assert loss == literal_check(raw, word)
            if loss == 0:
                winners.append((z,b))
    assert winners == [target]
    print('one omitted SAT bit',raw_digest(raw),'reports',len(reports),'complete verified words',
          2 * len(reports),'unique zero',winners,flush=True)


if __name__ == '__main__':
    extremes()
    local_cosets()
    whole_law()
    affine_fiber_norm_control()
    received_coarsening()
    received(12, 2935, 3582, [(-1,2),(-3,4)], 295841, common_zero=True)
    received(8, 158, 115, [(-1,2)], 417832, ambiguous=True)
    received(12, 2935, 3582, [(-1,2),(-3,4)], 295396, damaged=True, common_zero=True)
    measured, residual = received(8, 158, 115, [(-1,2)], 417832, ambiguous=True, common_zero=True, return_words=False)
    assert measured < residual
