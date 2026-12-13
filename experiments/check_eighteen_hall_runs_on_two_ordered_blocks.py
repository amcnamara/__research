"""A common residual face rules out 17 runs on two ordered side-four Hall blocks.

Regenerate the proof locally with the CaDiCaL bundled with Lean 4.19.0.
Each proof line is verified by an independent, positive-hint-only checker.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check_the_two_first_hall_reports_on_ordered_blocks import (
    FULL, collinear, edges, prices, word_catalogue,
)
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat


TRIPLE = 0x0111  # rows 0, 1, 2 and column 0
P0 = FULL ^ 1
NORMALIZED_SHA = '5ff09f73c3797efac2e04a5b8cf4859c0e9cc32d088948c943f5ed12227e785c'


def representatives():
    # A report on A at (P0, P0). Independently permute the other two
    # selected rows and the three columns away from column zero.
    maps = [(0, *rs, 3, 4, *cs)
            for rs in permutations((1, 2)) for cs in permutations((5, 6, 7))]
    legal = [v for v in combinations(range(8), 5) if 0 not in v or 4 not in v]
    result = {min(sum(1 << pi[i] for i in v) for pi in maps) for v in legal}
    assert len(legal) == 36 and len(result) == 13
    return result


def column_in_each_word(needs):
    for rectangle in needs.values():
        # A local transpose, if required, sends a row to a column.
        lines = [[4*i+j for j in range(4)] for i in range(4)]
        lines += [[4*i+j for i in range(4)] for j in range(4)]
        assert any(sum((rectangle >> i) & 1 for i in line) >= 3 for line in lines)
    assert Counter(m.bit_count() for m in needs.values()) == {4: 8, 6: 48}


class Face:
    """Local floors and equal-level comparisons on the retained 2077 pairs."""

    def __init__(self):
        self.needs = dict(zip(*word_catalogue(), strict=True))
        column_in_each_word(self.needs)
        self.menu, self.price = prices(self.needs, 16)
        self.axis = [v for v in range(FULL+1)
                     if v & TRIPLE != TRIPLE and self.price[v] >= 6
                     and (collinear(edges(FULL ^ v)) or v.bit_count() == 12)]
        assert Counter(16-v.bit_count() for v in self.axis) == {1: 3, 2: 15, 3: 13, 4: 18}
        self.line = {v for v in self.axis if collinear(edges(FULL ^ v))}
        self.single = [v for v in self.axis if self.price[v] == 7]
        assert set(self.single) == {FULL ^ e for e in edges(TRIPLE)}
        assert all(self.price[v] == 6 for v in self.axis if v not in self.single)
        self.names = {}
        self.true = self.variable('one')
        self.clauses = [(self.true,)]
        self.points = [(x, y) for x, y in product(self.axis, repeat=2)
                       if x in self.line or y in self.line]
        assert len(self.points) == 2077
        for x, y in self.points:
            self.add(-self.cap(x, y, 13), self.cap(x, y, 14))
            self.legal(x, y)
            for u in self.axis:
                if (u in self.line or y in self.line) and self.below(u, x):
                    self.compare((x, y), (u, y))
            for v in self.axis:
                if (x in self.line or v in self.line) and self.below(v, y):
                    self.compare((x, y), (x, v))
        self.start = len(self.clauses)
        for flip in (False, True):
            for s in self.axis:
                if s in self.line:
                    continue
                # At a fixed square s, three cheap single punctures are impossible.
                pairs = [(p, s) if flip else (s, p) for p in self.single]
                self.add(*(-self.cap(x, y, 13) for x, y in pairs))
        assert len(self.clauses) == self.start + 36
        self.normalize()
        self.variables = len(self.names)
        assert (self.variables, len(self.clauses)) == (22662, 622314)

    @staticmethod
    def below(lower, upper):
        return lower != upper and not lower & ~upper and (upper ^ lower).bit_count() <= 2

    def variable(self, name):
        return self.names.setdefault(name, len(self.names)+1)

    def add(self, *row):
        if self.true not in row:
            self.clauses.append(tuple(t for t in row if t != -self.true))

    def floor(self, x, y):
        return self.price[x] + self.price[y] + int(any(
            v in self.line and self.price[v] == 6 for v in (x, y)))

    def cap(self, x, y, k):
        if k >= 15:
            return self.true
        if k < self.floor(x, y) or self.price[x] == self.price[y] == 7:
            # The single-single pairs are maximal. Raise their labels to 15.
            return -self.true
        return self.variable((x, y, k))

    def bits(self, x, y):
        return tuple(self.variable((x, y, 'report', i)) for i in range(9))

    def legal(self, x, y):
        bits = self.bits(x, y)
        for mask, escape in ((x, bits[8]), (y, -bits[8])):
            for e in edges(FULL ^ mask):
                i, j = divmod(e.bit_length()-1, 4)
                self.add(escape, -bits[i], -bits[4+j])
        # At most three unselected vertices. Allowing larger words weakens the test.
        for row in combinations(bits[:8], 4):
            self.add(*row)

    def compare(self, upper, lower):
        for k in (13, 14, 15):
            self.add(-self.cap(*upper, k), self.cap(*lower, k))
            guard = (-self.cap(*upper, k), self.cap(*lower, k-1))
            if self.true not in guard:
                for p, q in zip(self.bits(*upper), self.bits(*lower), strict=True):
                    self.add(*guard, p, -q)
                    self.add(*guard, -p, q)

    def normalize(self):
        bits = self.bits(P0, P0)
        allowed = representatives()
        rows = [(-bits[8],)]
        for w in range(256):
            if w.bit_count() >= 5 and w not in allowed:
                rows.append(tuple(-bit if w >> i & 1 else bit for i, bit in enumerate(bits[:8])))
        self.clauses.extend(sorted(rows))

    def dimacs(self, with_triples):
        data = self.clauses
        if not with_triples:
            data = data[:self.start] + data[self.start+36:]
        return ('p cnf %d %d\n' % (self.variables, len(data))
                + ''.join(' '.join(map(str, row)) + ' 0\n' for row in data)).encode('ascii')


def check_restriction(face, output):
    assert 's SATISFIABLE' in output
    true = {int(t) for line in output.splitlines() if line.startswith('v ')
            for t in line.split()[1:] if int(t)}
    assert {abs(t) for t in true} == set(range(1, face.variables+1))
    assert len(true) == face.variables and face.true in true
    table = {}
    for x, y in product(face.axis, repeat=2):
        if x not in face.line and y not in face.line:
            table[x, y] = (12, min(face.menu[x]))
        else:
            level = next(k for k in (13, 14, 15) if face.cap(x, y, k) in true)
            bits = face.bits(x, y)
            selected = [1 << i for i, b in enumerate(bits[:8]) if b in true]
            word = sum(selected[:5]) * (-1 if bits[8] in true else 1)
            table[x, y] = level, word
    assert len(face.names) == face.variables
    down = {x: [u for u in face.axis if not u & ~x] for x in face.axis}
    comparisons = 0
    for (x, y), (level, word) in table.items():
        assert word in face.menu[x] or -word in face.menu[y]
        assert face.floor(x, y) <= level <= 15
        for u, v in product(down[x], down[y]):
            other, label = table[u, v]
            assert other + (word != label) <= level
            comparisons += (u, v) != (x, y)
    failures = [(side, hex(s)) for s in face.axis if s not in face.line
                for side in (0, 1)
                if all(table[(p, s) if side else (s, p)][0] == 13 for p in face.single)]
    assert failures
    print('Relaxation, strict comparisons, forbidden cheap triples', len(table), comparisons, failures)
    return table


def certify():
    if not __debug__:
        raise RuntimeError('This checker needs Python assertions enabled.')
    face = Face()
    solver = os.environ.get('CADICAL') or str(
        Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical')
    if not Path(solver).exists():
        solver = shutil.which('cadical') or solver
    with TemporaryDirectory() as root:
        formula, proof = Path(root)/'residual.cnf', Path(root)/'residual.lrat'
        formula.write_bytes(face.dimacs(False))
        control = subprocess.run([solver, '--plain', str(formula)], capture_output=True, text=True)
        assert control.returncode == 10
        check_restriction(face, control.stdout)
        data = face.dimacs(True)
        assert sha256(data).hexdigest() == NORMALIZED_SHA
        formula.write_bytes(data)
        print('Variables, clauses, SHA-256', face.variables, len(face.clauses), NORMALIZED_SHA)
        result = subprocess.run([solver, '--plain', '--lrat', '--no-binary', str(formula), str(proof)],
                                stdout=subprocess.DEVNULL)
        assert result.returncode == 20
        with proof.open() as stream:
            counts = verify_positive_lrat(face.clauses, stream)
        print('Independently checked RUP additions and antecedents', *counts)
        print('Proof SHA-256', sha256(proof.read_bytes()).hexdigest())


if __name__ == '__main__':
    certify()
