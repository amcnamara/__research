"""Release exactly two original checks, assigning a different pattern to each block.

The constructor takes only dense equations, total and marker functionals, and
public zero-sum triples. The finite checker supplies words separately. Binary
linear forms are bit masks with the low bit at coordinate zero.
"""

from dataclasses import dataclass
from itertools import chain

import numpy as np

from check_two_tied_marks_with_two_released_syndrome_taps import regular, route
from regular_three_check_amplification_of_binary_tensor_triples import triple_rows


@dataclass(frozen=True)
class Source:
    length: int
    checks: tuple
    total: int
    marker: int
    triples: tuple


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


class ThreeAnswers:
    def __init__(self, sources, *, k=None):
        s0, _, _ = sources
        B = s0.length
        if B < 8 or B % 8:
            raise ValueError("choose a positive multiple of eight")
        self.B = B
        self.k = 6*B*B if k is None else k
        self.L = self.k*B
        if self.k < 6 or self.k % 6:
            raise ValueError("repeat in multiples of six")
        # The first 3B abstract variables are the three dense words. Extra
        # variables below are deterministic XORs, in order of evaluation.
        self.functions = []
        eqs = []
        chains = []

        def define(x, y):
            z = 3*B + len(self.functions)
            self.functions.append((x, y))
            eqs.append((x, y, z))
            return z

        def linear(sites, output=False):
            row = list(sites)
            while len(row) > 3:
                row.append(define(row.pop(), row.pop()))
            if not output:
                eqs.append(tuple(row))
                return
            while len(row) >= 2:
                row.append(define(row.pop(), row.pop()))
            if row[0] < 3*B:  # single input, give it a separate output socket
                z = 3*B + len(self.functions)
                self.functions.append((row[0], None))
                eqs.append((row[0], z))
                return z
            return row[0]

        totals, markers = [], []
        for i, source in enumerate(sources):
            assert source.length == B
            assert all(0 < form < 1 << B
                       for form in (*source.checks, source.total, source.marker))
            for form in source.checks:
                linear(i*B+j for j in indices(form))
            h = linear((i*B+j for j in indices(source.total)), True)
            m = linear((i*B+j for j in indices(source.marker)), True)
            totals.append(h)
            markers.append(m)
            if i:
                eqs.append((markers[0], m))
            flat = [j for group in source.triples for j in group]
            assert len(set(flat)) == len(flat) and all(0 <= j < B for j in flat)
            for x, y, z in source.triples:
                chains.append(((i*B+x, i*B+y, i*B+z), self.k))
            chains.append(((h, m, define(h, m)), self.L//6))
        released = len(eqs), len(eqs)+1
        eqs.extend([(totals[i], totals[2]) for i in range(2)])

        # One path per abstract variable, of length its number of incidences
        # (minimum one). No special padding is needed for long XORs.
        count = [0]*(3*B + len(self.functions))
        for eq in eqs:
            assert len(set(eq)) == len(eq) and 1 <= len(eq) <= 3
            for j in eq:
                count[j] += 1
        self.count = np.maximum(count, 1)
        n = int(self.count.sum())
        first = [int(x) for x in np.cumsum(self.count)-self.count]
        next_copy = first.copy()

        def use(j):
            next_copy[j] += 1
            return next_copy[j]-1

        core = [tuple(map(use, eq)) for eq in eqs]
        for start, length in zip(first, self.count.tolist(), strict=True):
            core.extend((j-1, j) for j in range(start+1, start+length))
        m = len(core)
        degree = np.bincount(list(chain.from_iterable(core)), minlength=n)
        assert max(degree) <= 3
        self.marker = first[markers[0]]
        self.groups = 2*m + n - int(degree.sum()) + len(chains)
        self.fixed = D = 2*n + 5*self.groups
        self.size = 9*self.L//2 + 8*D
        self.t = self.size//8
        self.starts = list(range(2*n, D, 5))
        self.chains = chains
        self.pad = D + sum(3*length for _, length in chains)
        if 12*D >= self.L:
            raise ValueError("helper budget requires 12D < kB", D, self.L)
        assert self.size-self.pad >= 7*D >= 3

        endpoints = {}
        ptr = D
        for (x, y, z), length in chains:
            last = ptr+3*(length-1)
            for var, pair in ((x, (ptr, last)), (y, (ptr+1, last+1)),
                              (z, (last+2, last+2))):
                j = first[var]
                assert j not in endpoints and degree[j] < 3
                endpoints[j] = pair
            ptr += 3*length
        assert ptr == self.pad
        taps = iter(a+j for a in self.starts for j in range(3))
        raw = [tuple(x+offset for x in eq)+tuple(next(taps) for _ in range(3-len(eq)))
               for offset in (0, n) for eq in core]
        for j, d in enumerate(degree.tolist()):
            for u in range(3-d):
                if u == 0 and j in endpoints:
                    x, y = endpoints[j]
                    raw.extend(((j, x, next(taps)), (j+n, y, next(taps))))
                else:
                    raw.append((j, j+n, next(taps)))
        assert next(taps, None) is None
        start = len(raw)
        for a in self.starts:
            raw.extend(((a, a+3, a+4), (a+1, a+3, a+4),
                        (a+2, a+3, a+4), (a, a+1, a+2)))
        self.free = start, start+4

        def all_rows():
            yield from raw
            begin = D
            for _, length in chains:
                yield from triple_rows(begin, length)
                begin += 3*length
            assert len(raw) + self.pad-D - 2*len(chains) == begin == self.pad
            remainder = self.size-begin
            for i in range(remainder):
                yield tuple(begin+(i+j) % remainder for j in range(3))

        rows = np.fromiter(chain.from_iterable(all_rows()), dtype=np.int32).reshape(-1, 3)
        assert len(rows) == self.size
        route(rows, 2*n, start, [((i, 2), (m+i, 2)) for i in released])
        regular(rows)
        self.rows = rows
        self.totals = totals

    def lift(self, words):
        assert len(words) == 3
        bits = [(word >> j) & 1 for word in words for j in range(self.B)]
        for x, y in self.functions:
            bits.append(bits[x] if y is None else bits[x] ^ bits[y])
        word = np.zeros(self.size, dtype=np.uint8)
        core = np.repeat(bits, self.count)
        word[:2*len(core)] = np.tile(core, 2)
        for i in range(2):
            a = self.starts[i]
            if bits[self.totals[i]] ^ bits[self.totals[2]]:
                word[[a+1, a+2, a+3]] = 1
        ptr = self.fixed
        for group, length in self.chains:
            triple = [bits[x] for x in group]
            assert sum(triple) % 2 == 0
            word[ptr:ptr+3*length] = np.tile(triple, length)
            ptr += 3*length
        assert ptr == self.pad
        return word


def fair_budget(n):
    """Reserve 1/16 of a fixed fair tape for a single correction attempt."""
    width = 2*n + 6
    size = 1 << width
    return width, (2*size)//15, size//16


def sample_at_two_fifths(rows, free, default, shift, randbits):
    """Output a whole first address. Invalid outputs are allowed in this TV task.

    default is one known eligible syndrome. Pins agree with it except on
    the two entries of free. randbits(w) returns a fresh uniform w-bit integer.
    """
    n = len(rows)
    assert n % 8 == 0 and len(default) == len(shift) == n
    i, j = free
    assert i != j
    width, unit, reserve = fair_budget(n)
    ticket = randbits(width)
    s = bytearray(default)
    if ticket < 3*unit:
        other = 1 + ticket//unit
        s[i] ^= other & 1
        s[j] ^= other >> 1
    elif ticket < 3*unit + reserve:
        x, y = randbits(n), randbits(n)
        if max(x.bit_count(), y.bit_count()) <= n//8:
            def image(z):
                raw = np.frombuffer(z.to_bytes(n//8, "little"), dtype=np.uint8)
                bits = np.unpackbits(raw, bitorder="little")
                a, b, c = rows.T
                return bytearray(bits[a] ^ bits[b] ^ bits[c])

            trial, mate = image(x), image(y)
            if all((k == i or k == j or trial[k] == default[k]) and
                   mate[k] == (trial[k] ^ shift[k]) for k in range(n)):
                return trial
    return s
