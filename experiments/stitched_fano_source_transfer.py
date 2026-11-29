"""Exact source and complete named draws on a cycle of single-port stitched blocks."""

from functools import cache
from math import gcd
from random import SystemRandom

from near_optimal_binary_words_on_signed_sources import stitch_copies
from parity_scores_at_five_row_junctions import COLD, thermal_table
from perfect_fano_winding import integer_weights
from winding_at_signed_five_row_junctions import complete_source_word


def fano_source():
    scopes = [tuple(1+(i+d) % 7 for d in (0, 1, 3)) for i in range(7)]
    rows = tuple(tuple(-v if pattern >> j & 1 else v for j, v in enumerate(scope))
                 for scope in scopes for pattern, count in ((1, 5), (2, 5), (4, 5), (7, 3))
                 for _ in range(count))
    return scopes, rows


def at_scale(value, exponent, upward):
    """Round a nonnegative mantissa times a power of two to an integer at the chosen scale."""
    m, e = value
    if not m:
        return 0
    if e >= exponent:
        return m << (e-exponent)
    shift = exponent-e
    if shift >= m.bit_length():
        return int(upward)
    truncated = m >> shift
    return truncated + int(upward and (truncated << shift) != m)


class Directed:
    def __init__(self, precision, upward):
        self.precision = precision
        self.upward = upward

    def trim(self, m, exponent):
        if not m:
            return 0, 0
        shift = max(0, m.bit_length()-self.precision)
        r = at_scale((m, exponent), exponent+shift, self.upward)
        if r.bit_length() > self.precision:
            return r >> 1, exponent+shift+1
        return r, exponent+shift

    def times(self, a, b):
        return self.trim(a[0]*b[0], a[1]+b[1])

    def total(self, values):
        values = [v for v in values if v[0]]
        if not values:
            return 0, 0
        exponent = max(e+m.bit_length() for m, e in values)-self.precision
        return self.trim(sum(at_scale(v, exponent, self.upward) for v in values), exponent)

    def power(self, value, count):
        result = (1, 0)
        base = self.trim(value, 0)
        while count:
            if count & 1:
                result = self.times(result, base)
            count >>= 1
            if count:
                base = self.times(base, base)
        return result


class TransferBound:
    def __init__(self, family, precision, upward):
        self.math = ar = Directed(precision, upward)

        @cache
        def powered(j, count):
            return ar.power(family.h[j], count)

        @cache
        def mass(counts):
            result = (1, 0)
            for j, count in enumerate(counts):
                result = ar.times(result, powered(j, count))
            return result

        self.cell = {key: mass(counts) for key, counts in family.counts.items()}
        self.matrix = [[ar.total(self.cell[x, b] for x in family.words[start])
                        for b in (0, 1)] for start in (0, 1)]
        self.suffix = [[[(1, 0), (0, 0)], [(0, 0), (1, 0)]]]
        for _ in range(family.blocks):
            prior = self.suffix[-1]
            self.suffix.append([[ar.total(ar.times(self.matrix[i][j], prior[j][b])
                                          for j in (0, 1))
                                 for b in (0, 1)] for i in (0, 1)])

    def initial(self):
        return [self.suffix[-1][b][b] for b in (0, 1)]

    def next(self, here, first, remaining):
        return [self.math.times(self.matrix[here][b], self.suffix[remaining][b][first])
                for b in (0, 1)]


class StitchedSourceLaw:
    def __init__(self, rows, blocks, repetitions=1024, decorated=False, t=COLD):
        self.base = tuple(tuple(row) for row in rows)
        names = {abs(v) for row in self.base for v in row}
        if (not self.base or names != set(range(1, 8))
                or any(len(row) != 3 or len({abs(v) for v in row}) != 3 for row in self.base)):
            raise ValueError("expected proper signed triples with source names 1 through 7")
        if not (isinstance(blocks, int) and isinstance(repetitions, int)
                and blocks >= 1 and repetitions >= 1 and 0 < t < 1):
            raise ValueError("positive block and repetition counts and activity in (0,1) are required")
        self.blocks, self.repetitions = blocks, repetitions
        self.decorated, self.t = decorated, t
        hs = integer_weights(thermal_table(decorated, t))
        divisor = gcd(*hs)
        self.h = tuple(value//divisor for value in hs)
        self.counts = {}
        last = self.base[-1][-1]
        port = abs(last)-1
        self.words = [[x for x in range(128) if (x >> port) & 1 == b] for b in (0, 1)]
        for x in range(128):
            def truth(literal):
                return ((x >> (abs(literal)-1)) & 1) ^ (literal < 0)

            scores = [sum(truth(literal) for literal in row) for row in self.base]
            original = [repetitions*scores.count(j) for j in range(4)]
            original[scores[-1]] -= 1
            for b in (0, 1):
                shifted = original.copy()
                shifted[scores[-1]-truth(last)+(b ^ (last < 0))] += 1
                self.counts[x, b] = tuple(shifted)
        self.first_precision = 40+(blocks*repetitions*len(self.base)).bit_length()
        self._bounds = {}

    def bounds(self, precision):
        if precision not in self._bounds:
            self._bounds[precision] = tuple(TransferBound(self, precision, up) for up in (False, True))
        return self._bounds[precision]

    def _draw_index(self, weights, rng):
        width = prefix = 0
        precision = self.first_precision
        while True:
            extension = precision-width
            prefix = (prefix << extension) | rng.getrandbits(extension)
            width = precision
            low, high = (weights(engine) for engine in self.bounds(precision))
            scale = max(e+m.bit_length() for m, e in high if m)-precision
            lo = [at_scale(v, scale, False) for v in low]
            hi = [at_scale(v, scale, True) for v in high]
            total_lo, total_hi = sum(lo), sum(hi)
            upto_lo = upto_hi = 0
            for j, (lower, upper) in enumerate(zip(lo, hi)):
                upto_lo += lower
                if (total_lo and prefix*total_lo >= upto_hi << width
                        and (prefix+1)*total_hi <= upto_lo << width):
                    return j
                upto_hi += upper
            precision *= 2

    def sample_blocks(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        first = self._draw_index(lambda bound: bound.initial(), rng)
        here = first
        result = []
        for i in range(self.blocks):
            remaining = self.blocks-i-1
            next_bit = (self._draw_index(lambda bound: bound.next(here, first, remaining), rng)
                        if remaining else first)
            options = self.words[here]
            position = self._draw_index(lambda bound: [bound.cell[x, next_bit] for x in options], rng)
            result.append(options[position])
            here = next_bit
        return result

    def complete_blocks(self, blocks, rng):
        if len(blocks) != self.blocks or any(not isinstance(x, int) or not 0 <= x < 128 for x in blocks):
            raise ValueError("expected a seven-bit source word per block")
        sources = {7*j+i+1: (x >> i) & 1 for j, x in enumerate(blocks) for i in range(7)}
        clauses = stitch_copies(self.base*self.repetitions, self.blocks)
        return complete_source_word(clauses, self.decorated, self.t, sources, rng)

    def sample_full(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.complete_blocks(self.sample_blocks(rng), rng)


class FanoCutoffProposal:
    def __init__(self, blocks, repetitions=1024, decorated=False, t=COLD):
        scopes, rows = fano_source()
        self.target = StitchedSourceLaw(rows, blocks, repetitions, decorated, t)
        masks = [sum(1 << (i-1) for i in scope) for scope in scopes]
        self.nonzero_perfect = {x for x in range(1, 128)
                                if all((x & mask).bit_count() % 2 == 0 for mask in masks)}

    def sample_blocks(self, edit_limit=0, rng=None):
        if not isinstance(edit_limit, int) or edit_limit < 0:
            raise ValueError("the total raw edit budget must be a nonnegative integer")
        rng = SystemRandom() if rng is None else rng
        desired = self.target.sample_blocks(rng)
        candidate = []
        for x in desired:
            uniform = rng.getrandbits(7)
            candidate.append(x | uniform if x in self.nonzero_perfect else uniform)
        edits = sum((x ^ y).bit_count() for x, y in zip(candidate, desired))
        return desired if edits <= edit_limit else candidate

    def sample_full(self, edit_limit=0, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.target.complete_blocks(self.sample_blocks(edit_limit, rng), rng)

    def pooled_blocks(self, draws_per_block, rng=None):
        if not isinstance(draws_per_block, int) or draws_per_block < 1:
            raise ValueError("at least one uniform candidate per cell is required")
        rng = SystemRandom() if rng is None else rng
        result = []
        for x in self.target.sample_blocks(rng):
            first = rng.getrandbits(7)
            hit = first == x or any(rng.getrandbits(7) == x for _ in range(draws_per_block-1))
            result.append(x if hit else first)
        return result
