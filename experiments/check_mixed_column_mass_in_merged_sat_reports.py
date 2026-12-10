"""Compare ordinary and exceptional destinations on matched signed two-address SAT formulas."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from random import Random

from acquiring_merged_sat_words_from_damaged_quadratic_phases import MergedQuadraticReader
from check_hidden_fourier_columns_on_received_sat_formulas import dot
from check_merged_phase_reports_on_signed_sat_formulas import MergedFile
from check_returned_two_phase_words_on_received_sat_formulas import literal_check, old_probe, permuted, raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from correcting_damaged_quadratic_columns_in_projected_sat_words import DamagedColumnReader
from forward_primary_bits_under_coarsened_shift_measurements import shifted_sat_primary
from quantum_source_fingerprint import character, fwht
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula
from received_two_phase_sat_shift_formulas import paired_quadratic, permutation


class MixedFile(MergedFile):
    def __init__(self, clauses, pattern, *, conflict=False, negate_plane=False):
        super().__init__(clauses, pattern)
        self.conflict, self.negate_plane = conflict, negate_plane
        self.high_drift = cache(self._high_drift)

    def _high_drift(self, y):
        (slope, _), = self.core.base.sparse_row(True, y).items()
        return permutation(slope, self.width, inverse=True) >> self.half

    def first_bit(self, x, y):
        if y & 8:
            return dot(self.translation ^ y, x) ^ (self.relative * (y & 1))
        return super().first_bit(x, y)

    def second_bit(self, u, v):
        if u in self.plane:
            return super().second_bit(u,v) ^ (self.conflict and dot(v, 1 << self.half)) ^ self.negate_plane
        y = u ^ self.translation
        if not y & 8:
            return 0
        return paired_quadratic(v & (self.fiber-1), self.half) ^ dot(8, v) ^ dot(self.high_drift(y), v >> self.half)


def column_vectors(read):
    """Eight times N times the signed pre-final column, grouped by observed high half."""
    n, m = 1 << read.width, read.fiber
    blocks = defaultdict(dict)
    for u in read.plane:
        g = [0 if y & 8 else sum(character(u,x) * (1-2*read.first_bit(x,y)) for x in range(8))
             for y in range(n)]
        output = fwht(gv * (1 - 2*read.second_bit(u,v)) for v, gv in enumerate(fwht(g)))
        for c in range(m):
            row = output[c*m:(c+1)*m]
            if any(row):
                blocks[c][u] = row
    for y in range(n):
        if y & 8:
            u = y ^ read.translation
            low = fwht(1-2*read.second_bit(u,v) for v in range(m))
            zero = read.second_bit(u,0)
            high = sum((read.second_bit(u, m << j) ^ zero) << j for j in range(read.half))
            c = high ^ (y >> read.half)
            scale = (1 - 2*read.first_bit(0,y)) * 8*n//m
            blocks[c][u] = [scale * low[b ^ (y & (m-1))] for b in range(m)]
    return blocks


def parts(read, block, w, z):
    """Solve the original first parity by summing both signed orientations of each Fourier pair."""
    m, n = read.fiber, 1 << read.width
    sectors = [[0] * m for _ in range(3)]  # exceptional, ordinary, signed interference
    for u, row in block.items():
        inside = int(u not in read.plane)
        partner = block.get(u ^ w)
        other = int((u ^ w) not in read.plane)
        for b, v in enumerate(row):
            sectors[inside][b] += v*v
            if partner is not None:
                sectors[inside if inside == other else 2][b] += (1 - 2*z) * v * partner[b]
    denom = 2*n*(8*n)**2
    totals = tuple(Fraction(sum(row), denom) for row in sectors)
    maximum = Fraction(max(map(sum, zip(*sectors,strict=True))), denom)
    return totals, maximum


def direct_check(read, blocks):
    n = 1 << read.width
    g = [[1 - 2*read.first_bit(x,y) for x in range(n)] for y in range(n)]
    d = [[1 - 2*read.second_bit(u,v) for v in range(n)] for u in range(n)]
    direct = full_gate_amplitudes(g,d)
    for w in (3,8):
        grouped = defaultdict(Fraction)
        for (a,b), value in direct.items():
            grouped[dot(a,w), b >> read.half] += value**2
        for (z,c), got in grouped.items():
            assert got == sum(parts(read, blocks.get(c,{}), w, z)[0])


def trial(width, a, p, seed, *, pattern='clean', conflict=False, inconsistent=False, check_points=True):
    m = 1 << (width // 2)
    raw = permuted(two_address_formula(width, a, (m+1)*p, [(-1,2)], corrupt=inconsistent), seed)
    read = MixedFile(raw, pattern, conflict=conflict)
    goal = dot(a,3), p
    blocks = column_vectors(read)
    actual, fine = parts(read, blocks[p], 3, goal[0])
    if width == 8:
        direct_check(read, blocks)
    assert actual[1:] == (Fraction(1,4), 0) and fine <= Fraction(2,m)
    if conflict:
        assert actual[0] == 0
    elif pattern == 'clean':
        assert actual[0] == Fraction(1,2)
    cross = parts(read, blocks[p], 8, 0)[0]
    if not conflict and pattern == 'clean':
        assert cross[2] != 0
        mirror = MixedFile(raw, pattern, negate_plane=True)
        flipped = parts(mirror, column_vectors(mirror)[p], 8, 0)[0]
        assert flipped == (cross[0],cross[1],-cross[2])
    rho = Fraction(1,4) if conflict else Fraction(3,5)
    density = Fraction(1,4*m) if pattern == 'dispersed' else 0
    assert sum(actual) >= rho
    qs = [1 << i for i in range(read.half, width)]
    cost = lambda c: ([3],0)
    def run(ordinary):
        reader = MergedQuadraticReader(width, read.first_bit, read.second_bit, Fraction(1,m) if density else 0)
        reports = reader.merged_labels(qs,0,cost,rho,density,4,Random(65373),
                                       ordinary_incidence=ordinary,first_image_cap=2)
        losses = {}
        for report in reports:
            value, word = read.complete_report(report)
            assert value == literal_check(raw,word)
            losses[report] = value
        return losses, dict(reader.reads), dict(reader.tables.reads)
    fresh, stages, entries = run(1)
    prior, _, _ = run(0)
    assert fresh[goal] == min(fresh.values()) == int(inconsistent)
    old_word = old_probe(read.core.base)
    _, literal = read.core.complete(old_word)
    assert literal_check(raw,literal) == int(inconsistent)
    direct = shifted_sat_primary(width, read.first_bit, read.second_bit)
    loss, literal = read.complete(direct)
    assert literal_check(raw,literal) == loss == int(inconsistent)
    print('mixed received',width,pattern,'conflict',conflict,'inconsistent',inconsistent,
          len(raw),raw_digest(raw),'sectors',actual,'point maximum',fine,'linking parity',cross,
          'old reports',len(prior),'old best',min(prior.values(),default=None),
          'fresh',len(fresh),'cost',fresh[goal],'direct',loss,stages,entries,flush=True)
    if width == 12 and conflict:
        assert {c for _,c in prior} == {p ^ 1} and min(prior.values()) > 0
        assert {c for _,c in fresh} == {p, p ^ 1} and len(fresh) == 4
    if width == 12 and conflict and check_points:
        point = DamagedColumnReader(width, read.first_bit, read.second_bit, 0)
        candidates = point.true_labels(lambda _: ([3], 0), rho, 0, 4, 1, Random(65373))
        checked = 0
        best = None
        for label in sorted(candidates):
            cost, word = read.complete(label)
            assert cost == literal_check(raw, word)
            checked += 1
            best = cost if best is None else min(best, cost)
            if cost == 0:
                break
        print('old complete-point entry',len(candidates),'literal scans until first pass or exhaustion',checked,
              'best',best,dict(point.tables.reads),flush=True)
        assert (len(candidates), checked, best) == (8192, 3316, 0)


def first_image_boundary():
    width, first, high = 8, 158, 7
    half = width // 2
    fiber, n = 1 << half, 1 << width
    raw = permuted(two_address_formula(width, first, (fiber + 1) * high, [(-1,2)]), 521489)
    read = MergedFile(raw, 'clean')
    base = read.core.base
    def second(u, v):
        return base.second_bit(u,v) ^ paired_quadratic(v & (fiber - 1), half)
    g = [[1 - 2*base.first_bit(x,y) for x in range(n)] for y in range(n)]
    d = [[1 - 2*second(u,v) for v in range(n)] for u in range(n)]
    support = {ab: v*v for ab, v in full_gate_amplitudes(g,d).items() if v}
    assert support == {(first, high*fiber + lo): Fraction(1,fiber) for lo in range(fiber)}
    high_rows = [1 << j for j in range(half, width)]
    def first_map(_c):
        return [1 << j for j in range(width)], 0
    def run(cap):
        reader = MergedQuadraticReader(width, base.first_bit, second, 0)
        return reader.merged_labels(high_rows, 0, first_map, 1, 0, 0, Random(55324),
                                    ordinary_incidence=1, first_image_cap=cap)
    assert run(2) == set()
    charged = run(n)
    assert len(charged) == n and (first,high) in charged
    _, word = read.core.complete((first, (fiber + 1)*high))
    assert literal_check(raw,word) == 0
    # On the competing-destination family these are the actual point reader's
    # fixed floors. At m=32 the regular rows and every exceptional slice miss.
    point_width = 32
    max_regular = Fraction(1, 1 << (point_width // 4))
    max_exceptional = max_regular + Fraction(1, 1 << (point_width // 2))
    assert max_regular + Fraction(1,256) < Fraction(1,64)
    assert max_exceptional < Fraction(1,32)
    print('first-image boundary',len(raw),raw_digest(raw),'rank',width,'charged labels',len(charged),
          'actual mass',sum(support.values()),'point mass',max(support.values()),'literal',0,
          'growing point floors', point_width, max_regular, max_exceptional,flush=True)


if __name__ == '__main__':
    first_image_boundary()
    trial(8, 158, 7, 521489)
    trial(8, 158, 7, 521489, pattern='dispersed')
    trial(12, 2935, 51, 649352, conflict=True)
    trial(8, 157, 12, 521918, inconsistent=True)
