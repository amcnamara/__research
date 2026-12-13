"""The common residual below two free side-four blocks and two switches.

Default: verify three positive comparison tables, the emitted array, both
physical words and two UNSAT certificates. Use --emit-only to reproduce
the CNF hashes without the solver and --tables for the positive checks alone.
The proofs are regenerated in a temporary directory, not trusted as axioms.
"""

import os
import shutil
import subprocess
import sys
from functools import cache
from hashlib import file_digest
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_the_seventeenth_hall_run_on_eleven_per_shore import certified_selector, native, trace
from check_two_slices_of_the_nineteenth_hall_run import (
    FULL, TRIPLE, Slices, collinear, edges, prices, representatives,
    verify_positive_lrat, word_catalogue,
)


DIAMOND = (3, 1, 2, 0)
CHECKSUM = {
    'local': '370ce69749868c0ff85c287ccccdbc056332bbde49b5afcf9b7f27bdac5bc42f',
    'switch': '30b5842a1d4252ade8e16fb09a72d4a0843b3cdf0a594f7c352d72ae4c525117',
}


def orbit_minima():
    """Nine binary choices. Bit i is one if corner i reports switch two."""
    maps = [[3*j+i if transposed else 3*i+j for i in rows for j in cols]
            for rows, cols, transposed in product(permutations(range(3)),
                                                  permutations(range(3)), (False, True))]
    minima = {min(sum(((mask >> e) & 1) << i for i, e in enumerate(perm)) ^ inv
                  for perm in maps for inv in (0, 511)) for mask in range(512)}
    assert sorted(minima) == [0, 1, 3, 7, 10, 11, 14, 15, 27, 29, 78, 84, 85]
    return minima


class BothOrders(Slices):
    """Reuse the earlier thresholds and report notation. Include both switch orders."""

    def __init__(self, shape=(1, 2), orders=DIAMOND):
        self.need = dict(zip(*word_catalogue(), strict=True))
        self.menu, self.price = prices(self.need, 16)
        self.p = tuple(FULL ^ e for e in edges(TRIPLE))
        axis = [x for x in range(65536) if x & TRIPLE != TRIPLE and self.price[x] == 6]
        self.d = tuple(x for x in axis if x.bit_count() == 14 and collinear(edges(x ^ FULL)))
        self.t = tuple(x for x in axis if x.bit_count() == 13 and collinear(edges(x ^ FULL)))
        self.s = tuple(x for x in axis if x.bit_count() == 12 and
                       (~x & TRIPLE).bit_count() in shape)
        assert tuple(map(len, (self.p, self.d, self.t, self.s))) == (3, 15, 13, 9*len(shape))
        for g in self.s:
            cells = [divmod(e.bit_length()-1, 4) for e in edges(g ^ FULL)]
            assert all(len(set(a)) == 2 for a in zip(*cells))
        self.axis = self.p + self.d + self.t + self.s
        self.names = {}
        assert self.variable('one') == 1
        self.db = [(1,)]
        self.points = [(x, y, z) for z in orders for x, y in product(self.axis, repeat=2)
                       if x not in self.s or y not in self.s]
        self.corners = list(product(self.p, repeat=2))
        covers = {x: [y for y in self.axis if y != x and not y & ~x and
                      all(u in (x, y) or u & ~x or y & ~u for u in self.axis)]
                  for x in self.axis}
        for at in self.points:
            x, y, z = at
            for k in range(self.floor(at), 17):
                self.add(-self.cap(at, k), self.cap(at, k+1))
            bits = self.report(at)
            a, b, u, v = bits[8:]
            if not z & 1:
                self.add(-u)
            if not z & 2:
                self.add(-v)
            self.add(a, b, u, v)
            for first, second in combinations(bits[8:], 2):
                self.add(-first, -second)
            for tag in (u, v):
                for bit in bits[:8]:
                    self.add(-tag, bit)  # deterministic padding of a switch
            for row in combinations(bits[:8], 4):
                self.add(*row)
            for rev, g, h, tag in ((False, x, y, a), (True, y, x, b)):
                for e in edges(FULL ^ g):
                    i, j = divmod(e.bit_length()-1, 4)
                    self.add(-tag, -bits[i], -bits[4+j])
                    if g in self.p and h in self.s:
                        for bit in (bits[i], bits[4+j]):
                            self.add(-self.cap(at, 13+z.bit_count()), -tag, -bit)
                for child in covers[g]:
                    if child not in self.s or h not in self.s:
                        self.compare((h, child, z) if rev else (child, h, z), at)
            for j in (1, 2):
                if z & j and z ^ j in orders:
                    self.compare((x, y, z ^ j), at)
        for z in orders:
            for rev in (False, True):
                for s in self.s:
                    self.add(*(-self.cap((p, s, z) if rev else (s, p, z), 13+z.bit_count())
                               for p in self.p))
                for g, h in combinations(self.d, 2):
                    if self.price[g & h] == 6:
                        self.add(*(-self.cap((p, d, z) if rev else (d, p, z), 14+z.bit_count())
                                   for d in (g, h) for p in self.p))
        # The old 15- and 16-cap refutations apply even if other switch settings
        # exist. Keep their high-corner consequences in the comparison tables.
        for z in orders:
            if z != 3:
                self.add(*(-self.cap((x, y, z), 15+z.bit_count()) for x, y in self.corners))

    def normalize(self, case):
        p = self.p[0]
        hi = self.report((p, p, 3))
        if case == 'local':
            self.add(hi[8])
            choices = representatives()
            for w in range(256):
                if w.bit_count() >= 5 and w not in choices:
                    self.add(*(-b if w >> i & 1 else b for i, b in enumerate(hi[:8])))
        else:
            assert case == 'switch'
            for x, y in self.corners:
                self.add(*self.report((x, y, 3))[10:])
            allowed = orbit_minima() - {0}
            for mask in range(512):
                if mask not in allowed:
                    self.add(*(self.report((x, y, 3))[10 if mask >> i & 1 else 11]
                               for i, (x, y) in enumerate(self.corners)))
        # Only at the nine maximal inputs require any large-block word to be exact.
        for x, y in self.corners:
            bits = self.report((x, y, 3))
            for b in bits[8:10]:
                for row in combinations(bits[:8], 6):
                    self.add(-b, *(-k for k in row))

    def floor(self, at):
        x, y, z = at
        extra = x in self.d+self.t or y in self.d+self.t
        both = (x in self.d and y in self.d+self.t) or (x in self.t and y in self.d)
        return self.price[x]+self.price[y]+extra+both+z.bit_count()

    def cap(self, at, k):
        if k >= 17:
            return 1
        x, y, z = at
        if k < self.floor(at) or (z == 3 and x in self.p and y in self.p):
            return -1
        return self.variable((at, k))

    @cache
    def report(self, at):
        return tuple(self.variable(('r', at, i)) for i in range(12))

    def compare(self, lo, hi):
        eq = self.variable(('eq', lo, hi))
        for k in range(self.floor(hi), 18):
            self.add(-self.cap(hi, k), self.cap(lo, k))
            self.add(-self.cap(hi, k), self.cap(lo, k-1), eq)
        for p, q in zip(self.report(lo), self.report(hi), strict=True):
            self.add(-eq, p, -q)
            self.add(-eq, -p, q)


def control(solver, path, shapes, orders):
    t = BothOrders(shapes, orders)
    f = path/'table.cnf'
    t.write(f)
    result = subprocess.run([solver, '--plain', '-q', str(f)], capture_output=True, text=True)
    assert result.returncode == 10
    yes = {int(b) for row in result.stdout.splitlines() if row.startswith('v ')
           for b in row.split()[1:] if int(b) > 0}
    assert all(any((q in yes if q > 0 else -q not in yes) for q in row) for row in t.db)
    table = {}
    for at in t.points:
        x, y, z = at
        level = next(k for k in range(t.floor(at), 18) if t.cap(at, k) in yes)
        bits = t.report(at)
        tag, = [i for i, b in enumerate(bits[8:]) if b in yes]
        word = sum([1 << i for i, b in enumerate(bits[:8]) if b in yes][:5])
        if tag < 2:
            assert word in t.menu[at[tag]]
            if at[tag] in t.p and at[1-tag] in t.s and level == 13+z.bit_count():
                i, j = divmod((FULL ^ at[tag]).bit_length()-1, 4)
                assert not word & (1 << i | 16 << j)
        else:
            assert z & (1 << (tag-2))
            word = 0
        table[at] = level, (tag, word)
    down = {x: [v for v in t.axis if not v & ~x] for x in t.axis}
    comparisons = 0
    for (x, y, z), (l, w) in table.items():
        for a, b, v in product(down[x], down[y], orders):
            if not v & ~z and (a, b, v) in table:
                k, r = table[a, b, v]
                assert k + (r != w) <= l
                comparisons += 1
    peaks = {z: max(table[x, y, z][0] for x, y in t.corners) for z in orders}
    assert all(peaks[z] >= min(17, 16+z.bit_count()) for z in orders)
    print("Square types, layers, points, all comparisons, maxima", shapes, orders,
          len(table), comparisons, peaks, flush=True)
    t.report.cache_clear()


def refute(solver, path, case, emit_only=False):
    t = BothOrders()
    t.normalize(case)
    assert len(t.points) == 8308 and len(t.names) == 159728
    f, proof = path/'face.cnf', path/'steps.lrat'
    t.write(f)
    with f.open('rb') as formula:
        assert file_digest(formula, 'sha256').hexdigest() == CHECKSUM[case]
    if not emit_only:
        result = subprocess.run([solver, '--plain', '-q', '--lrat', '--no-binary', str(f),
                                 str(proof)], stdout=subprocess.DEVNULL)
        assert result.returncode == 20
        with proof.open() as lines:
            counts = verify_positive_lrat(t.db, lines)
        with proof.open('rb') as src:
            print(case, "RUP additions, hints, proof hash", *counts,
                  file_digest(src, 'sha256').hexdigest(), flush=True)
    t.report.cache_clear()


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--emit-only'], ['--tables']):
        raise SystemExit('Enable assertions and use at most one of --emit-only or --tables.')
    engine = os.environ.get('CADICAL') or str(
        Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical')
    if not Path(engine).exists():
        engine = shutil.which('cadical') or engine
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        if '--emit-only' not in sys.argv:
            control(engine, work, (1,), DIAMOND)
            control(engine, work, (2,), DIAMOND)
            control(engine, work, (1, 2), (3, 1, 0))
            chosen, levels = certified_selector()
            last = trace(chosen, levels, 2, root=FULL)
            assert [masks for masks, _ in last] == [(0, 0, 1, 1), (0, 0, 0, 1)]
            native(last)
        if '--tables' not in sys.argv:
            for kind in ('switch', 'local'):
                refute(engine, work, kind, '--emit-only' in sys.argv)
