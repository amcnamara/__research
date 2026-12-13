"""Two free side-four Hall blocks followed by a single independent permission.

The cap-18 reduction leaves a 16-run residual. Keep both values of the
extra permission and check the order relations across them by positive RUP.
"""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, product
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check_companion_deletions_at_the_side_four_hall_punctures import (
    children, prices, two_block_legal,
)
from check_eighteen_hall_runs_on_two_ordered_blocks import (
    FULL, TRIPLE, collinear, edges, representatives, word_catalogue,
)
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat


def voluntary():
    """A genuine legal return on the four small old rows and two switch slices."""
    need = {}
    for chosen in combinations(range(8), 5):
        w = sum(1 << i for i in chosen)
        mask = two_block_legal(w)
        if mask is not None:
            need[w] = mask
    legal, _ = prices(need, 8)
    choice = (0, 0, 0, 13, 0, 7, 0, 7, 0, 0, 11, 11, 14, 7, 11, 7)

    def base(g):
        a, b = choice[g & 15], choice[g >> 4]
        default = (a & 3) | ((a >> 2) << 4) | 12 if a else (
            ((b & 3) << 2) | ((b >> 2) << 6) | 48 if b else 0)
        return {0xf3: 220, 0x33: 244}.get(g, default)

    def extend(w):
        if w == 256:  # the singleton on side five
            return 16 | (31 << 5)
        return (w & 15) | 16 | ((w >> 4) << 5) if w else 0

    def levels(table):
        result = []
        for g, w in enumerate(table):
            result.append(max([1] + [result[h] + int(w != table[h])
                                     for h in children(g) if table[h]]) if w else 0)
        return result

    old = [base(g) for g in range(256)]
    both = [*old, *(w or 256 for w in old)]
    both[0x133] = 61
    raw = list(map(extend, both))
    for g, w in enumerate(raw):
        assert bool(w) == bool(legal[g & 255] or g >> 8)
        if w:
            assert w.bit_count() == 6
            for i, j in product(range(5), repeat=2):
                if w >> i & 1 and w >> (5+j) & 1:
                    assert i//2 > j//2 or (i//2 == j//2 and
                                            g >> (4*(i//2)+2*(i%2)+j%2) & 1)
    assert 61 in legal[0x33]
    assert [old[g] for g in (0xb3, 0x33, 0x23)] == [61, 244, 61]
    assert [both[g] for g in (0x1b3, 0x133, 0x33, 0x23)] == [61, 61, 244, 61]
    assert max(levels(old)) == 6 and max(levels(raw)) == 7
    print('Small returning selectors, maxima', len(old), len(both), 6, 7)


class Slices:
    """Both 2,077-point restrictions with the single-switch comparisons."""

    def __init__(self, linked=True):
        self.need = dict(zip(*word_catalogue(), strict=True))
        self.menu, self.price = prices(self.need, 16)
        self.p = tuple(FULL ^ e for e in edges(TRIPLE))
        axis = [x for x in range(65536) if x & TRIPLE != TRIPLE and self.price[x] == 6]
        self.d = tuple(x for x in axis if x.bit_count() == 14 and collinear(edges(x ^ FULL)))
        self.t = tuple(x for x in axis if x.bit_count() == 13 and collinear(edges(x ^ FULL)))
        self.s = tuple(x for x in axis if x.bit_count() == 12)
        assert tuple(map(len, (self.p, self.d, self.t, self.s))) == (3, 15, 13, 18)
        self.axis = self.p + self.d + self.t + self.s
        self.names = {}
        assert self.variable('one') == 1
        self.db = [(1,)]
        self.points = [(x, y, z) for z in (1, 0) for x, y in product(self.axis, repeat=2)
                       if x not in self.s or y not in self.s]
        covers = {x: [y for y in self.axis if y != x and not y & ~x and
                      all(u in (x, y) or u & ~x or y & ~u for u in self.axis)]
                  for x in self.axis}
        for x, y, z in self.points:
            at = x, y, z
            for k in range(13+z, 16):
                self.add(-self.cap(at, k), self.cap(at, k+1))
            bits = self.report(at)
            a, b = bits[8:10]
            switch = bits[-1] if z else -1
            if not z:
                self.add(-bits[-1])
            self.add(a, b, switch)
            self.add(-a, -b)
            self.add(-a, -switch)
            self.add(-b, -switch)
            for g, tag in ((x, a), (y, b)):
                for e in edges(FULL ^ g):
                    i, j = divmod(e.bit_length()-1, 4)
                    self.add(-tag, -bits[i], -bits[4+j])
            for row in combinations(bits[:8], 4):
                self.add(*row)
            for reverse, g, h, tag in ((False, x, y, a), (True, y, x, b)):
                if g in self.p and h in self.s:
                    # Cheap single holes avoid both endpoints in a local report.
                    i, j = divmod((FULL ^ g).bit_length()-1, 4)
                    for bit in (bits[i], bits[4+j]):
                        self.add(-self.cap(at, 13+z), -tag, -bit)
                for child in covers[g]:
                    if child not in self.s or h not in self.s:
                        self.compare((h, child, z) if reverse else (child, h, z), at)
            if z and linked:
                self.compare((x, y, 0), at)
        for z in (1, 0):
            for reverse in (False, True):
                for s in self.s:
                    self.add(*(-self.cap((p, s, z) if reverse else (s, p, z), 13+z)
                               for p in self.p))
        bits = self.report((self.p[0], self.p[0], 1))
        self.add(bits[8])  # a local choice exists by the earlier 15-run refutation
        allowed = representatives()
        for w in range(256):
            if w.bit_count() >= 5 and w not in allowed:
                self.add(*(-bit if w >> j & 1 else bit for j, bit in enumerate(bits[:8])))

    def floor(self, at):
        x, y, z = at
        extra = x in self.d+self.t or y in self.d+self.t
        return self.price[x]+self.price[y]+int(extra)+int(x in self.d and y in self.d)+z

    def cap(self, at, k):
        if k >= 16:
            return 1
        x, y, z = at
        if k < self.floor(at) or (z and x in self.p and y in self.p):
            return -1
        return self.variable((at, k))

    def variable(self, key):
        return self.names.setdefault(key, len(self.names)+1)

    @cache
    def report(self, at):
        return tuple(self.variable((at, i)) for i in range(11))

    def add(self, *row):
        if 1 not in row:
            self.db.append(tuple(t for t in row if t != -1))

    def compare(self, lower, upper):
        for k in range(self.floor(lower), 17):
            a, b = -self.cap(upper, k), self.cap(lower, k)
            self.add(a, b)
            guard = self.cap(lower, k-1)
            if 1 not in (a, guard):
                for p, q in zip(self.report(lower), self.report(upper), strict=True):
                    self.add(a, guard, p, -q)
                    self.add(a, guard, -p, q)

    def write(self, path):
        with path.open('w') as f:
            print('p cnf', len(self.names), len(self.db), file=f)
            for row in self.db:
                f.write(' '.join(map(str, row)) + ' 0\n')
        print('Variables, clauses, SHA-256', len(self.names), len(self.db),
              sha256(path.read_bytes()).hexdigest(), flush=True)


def refute(t, path, solver):
    f, proof = path/'face.cnf', path/'face.lrat'
    t.write(f)
    assert (len(t.names), len(t.db)) == (55267, 1479681)
    result = subprocess.run([solver, '--plain', '--lrat', '--no-binary', str(f), str(proof)],
                            stdout=subprocess.DEVNULL)
    assert result.returncode == 20
    with proof.open() as lines:
        counts = verify_positive_lrat(t.db, lines)
    print('Verified RUP additions, positive hints', *counts,
          'proof digest', sha256(proof.read_bytes()).hexdigest(), flush=True)


def independent_layers(t, path, solver):
    """A legal table on each retained slice, with no comparisons between them."""
    f = path/'unlinked.cnf'
    t.write(f)
    result = subprocess.run([solver, '--plain', str(f)], capture_output=True, text=True)
    assert result.returncode == 10
    yes = {int(b) for row in result.stdout.splitlines() if row.startswith('v ')
           for b in row.split()[1:] if int(b) > 0}
    assert all(any((q in yes if q > 0 else -q not in yes) for q in row) for row in t.db)
    table = {}
    for at in t.points:
        x, y, z = at
        level = next(k for k in range(13, 17) if t.cap(at, k) in yes)
        bits = t.report(at)
        tag, = [i for i, bit in enumerate(bits[8:]) if bit in yes]
        w = sum([1 << i for i, bit in enumerate(bits[:8]) if bit in yes][:5])
        assert (tag == 0 and w in t.menu[x] or tag == 1 and w in t.menu[y] or tag == 2 and z)
        assert t.floor(at) <= level <= 16
        table[at] = level, (tag, w if tag < 2 else 0)
    down = {x: [v for v in t.axis if not v & ~x] for x in t.axis}
    violations = 0
    for (x, y, z), (level, word) in table.items():
        for a, b in product(down[x], down[y]):
            if (a, b, z) in table:
                child, label = table[a, b, z]
                assert child + (word != label) <= level
        if z:
            child, label = table[x, y, 0]
            violations += child + (word != label) > level
    assert violations
    print('Separate slices', len(table), 'vertical violations', violations,
          'ranks', sorted(Counter(k for k, _ in table.values()).items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    engine = os.environ.get('CADICAL') or str(
        Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical')
    if not Path(engine).exists():
        engine = shutil.which('cadical') or engine
    voluntary()
    with TemporaryDirectory() as root:
        independent_layers(Slices(False), Path(root), engine)
        Slices.report.cache_clear()
        refute(Slices(), Path(root), engine)
