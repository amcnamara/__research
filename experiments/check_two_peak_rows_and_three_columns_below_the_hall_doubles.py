"""The price-four peak grid, with up to four independently deletable permissions."""

from base64 import b64decode
from functools import cache
from hashlib import sha256
from itertools import combinations, product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zlib import decompress

from check_companion_deletions_at_the_side_four_hall_punctures import STAGES
from check_the_two_first_hall_reports_on_ordered_blocks import (
    FULL, collinear, edges, prices, submasks, word_catalogue,
)
from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat


ROOT = 0xff77
BRIDGE = 0x0800
PEAKS = (0x3777, 0x5777, 0x6777)
NEED = dict(zip(*word_catalogue(), strict=True))
MENU, PRICE = prices(NEED, 16)


@cache
def forbidden(g):
    """Edges absent somewhere in the equal-price lower cone, including at g."""
    answer = 0
    for h in submasks(g):
        if PRICE[h] == PRICE[g]:
            answer |= FULL ^ h
    return answer


def geometry():
    def core(g):
        return {w for w in MENU[g] if not NEED[w] & forbidden(g)}

    assert PRICE[ROOT] == 6 and core(ROOT) == {124}
    assert all(PRICE[x & y] == 4 for x, y in combinations(PEAKS, 2))
    assert [core(p) for p in PEAKS] == [{55}, {87}, {103}]
    for p in PEAKS:
        assert PRICE[p] == 4 and not p & BRIDGE
        upper = p | BRIDGE
        assert not upper & ~ROOT and PRICE[upper] == 5 and 124 not in MENU[upper]
        # Check every submask with the independently enabled cell, including
        # those where the local mask without this extra cell has no report.
        for g in submasks(p):
            for word in MENU[g | BRIDGE]:
                assert NEED[word] & BRIDGE or word in MENU[g]
    print('Peak cores and upper masks', [core(p) for p in PEAKS],
          [hex(p | BRIDGE) for p in PEAKS])


def checked_lifts():
    """Check the local price lift on the grid only. It fails on the whole cone."""
    assert not MENU[BRIDGE] and PRICE[BRIDGE] == 0
    assert PRICE[0x3377] == PRICE[0x3b77] == 4
    for g in with_meets(PEAKS):
        h = g | BRIDGE
        assert PRICE[g] == 4 and PRICE[h] == 5
        assert not g & BRIDGE and not h & ~ROOT
        assert MENU[h] == MENU[g] | {244} and NEED[244] == 0x0f00
        assert BRIDGE & NEED[244]
        common = {w for w in MENU[g] if not NEED[w] & forbidden(g)}
        lifted = {w for w in MENU[h] if not NEED[w] & forbidden(h)}
        robust = forbidden(g) & forbidden(h)
        assert lifted == common | {244}
        assert common == {w for w in MENU[g] if not NEED[w] & robust}
        if g in PEAKS:
            assert common == {dict(zip(PEAKS, (55, 87, 103)))[g]}
        print('Peak or meet, lifted price, common words, robust losses',
              hex(g), PRICE[h], sorted(lifted), hex(g & robust))
    # Check both activation orders, including crossed settings of the two
    # internal coordinates. The levels are those of the original game.
    meets = comparisons = 0
    for a, b in product((0, BRIDGE), repeat=2):
        for x, y in product(PEAKS, repeat=2):
            assert PRICE[(x | a) & (y | b)] == 4 + int(bool(a & b))
            meets += 1
    for a, b, c, d in product((0, BRIDGE), repeat=4):
        if c & ~a or d & ~b:
            continue
        for x, y, xx, yy in product(PEAKS, repeat=4):
            u, v = x | a, y | b
            r, s = (x & xx) | c, (y & yy) | d
            assert not (r & ~u or s & ~v)
            assert PRICE[u]+PRICE[v]-PRICE[r]-PRICE[s] == (a != c)+(b != d)
            if a != c:
                assert 244 not in MENU[r]
            if b != d:
                assert 244 not in MENU[s]
            comparisons += 1
    assert (meets, comparisons) == (36, 729)
    companion_words = 0
    for g, menu in enumerate(MENU):
        assert bool(menu) == (PRICE[g] > 0)
        for w in menu:
            assert any(PRICE[g ^ e] >= PRICE[g]-1 for e in edges(NEED[w]))
            companion_words += 1
    print('Mixed meets, two-axis comparisons, companion reports',
          meets, comparisons, companion_words)


def initial_control():
    # A candidate on the earlier 18 masks. The first byte stores level and
    # block, the second the five-vertex mask, in stage-product order.
    raw = decompress(b64decode(
        'eNqtkTsOhDAMRA+A0mMbiSOkTLXnSbESjQVVjp0D7NgBluyvWo0YRZmnsVFCCaemal9zSZMKBM+'
        'h9DLCSW3COYdvPfraM7kEudTmjJzV/W/MkUqRgpvEK2+SeSPkpBR5ofvZADcGFBhQxjvDy8EM9X'
        'OP6Zw1PxnTOwMKjE9a27w2izN833nYLj12f/SYZ2QQFxNVrlSxJ3xEPqp79++El0QebefRe+ALe'
        'm6m3z3iL8fzziRjTCcTe4aTMe6RtAnnvke9x9riddYD4CC/GQ=='))
    axis = sum(STAGES, ())
    reports = [(b % 16, -w if b >= 16 else w)
               for b, w in zip(raw[::2], raw[1::2], strict=True)]
    table = dict(zip(product(axis, repeat=2), reports, strict=True))
    assert table[ROOT, ROOT] == (13, 124)
    comparisons = turns = 0
    for (x, y), (level, label) in table.items():
        assert label in MENU[x] or -label in MENU[y]
        extra = any(PRICE[u] == 6 and collinear(edges(FULL ^ u)) for u in (x, y))
        assert PRICE[x]+PRICE[y]+extra <= level <= 13
        lower = upper = False
        for (a, b), (rank, other) in table.items():
            if not a & ~x and not b & ~y:
                assert rank + (label != other) <= level
                comparisons += (a, b) != (x, y)
                lower |= label * other < 0
            if not x & ~a and not y & ~b:
                upper |= label * other < 0
        turns += lower and upper
    for x, group in product(axis, STAGES):
        assert any(table[x, g][0] > PRICE[x]+PRICE[g] for g in group)
        assert any(table[g, x][0] > PRICE[x]+PRICE[g] for g in group)
    print('Initial partial table, strict comparisons, points inside tag returns',
          len(table), comparisons, turns)


def with_meets(group):
    return sorted([*group, *(x & y for x, y in combinations(group, 2))])


class TerminalGrid:
    """Necessary comparisons, with level excess truncated to 0, 1 or 2+."""

    def __init__(self, k, *, local_lift=False):
        self.k = k
        self.db = []
        self.ids = {}
        rows, columns = PEAKS[:2], PEAKS
        left, right = with_meets(rows), with_meets(columns)
        all_on = (1 << k)-1
        for x, y, z in product(left, right, range(all_on+1)):
            point = (x, y, z)
            self.clause(-self.cheap(point), self.bounded(point))
            bits = self.bits(point)
            tags = bits[8:]
            self.clause(*tags)
            for i, j in combinations(tags, 2):
                self.clause(-i, -j)
            for i in range(k):
                if not z >> i & 1:
                    self.clause(-tags[2+i])
            for g, active in zip((x, y), tags[:2], strict=True):
                for e in edges(forbidden(g)):
                    i, j = divmod(e.bit_length()-1, 4)
                    clause = (-active, -bits[i], -bits[j+4])
                    # A cheap answer has to survive each equal-price submask.
                    if g & e:
                        self.clause(-self.cheap(point), *clause)
                    else:
                        self.clause(*clause)
                for row in combinations(bits[:8], 4):
                    self.clause(-active, *row)
            # A single equal-price deletion cannot invalidate two bounded
            # reports against different opposite peaks, making both cheap.
            for side, axis, opposite, choices in ((0, x, y, columns), (1, y, x, rows)):
                for pair in combinations(choices, 2):
                    if opposite != pair[0]:
                        continue
                    losses = forbidden(axis) & axis
                    if local_lift:
                        # Only use a shared losing edge that can be removed
                        # at constant price with either setting of 0800.
                        losses &= forbidden(axis | BRIDGE)
                    for e in edges(losses):
                        i, j = divmod(e.bit_length()-1, 4)
                        banned = []
                        for peak in pair:
                            q = (axis, peak, z) if side == 0 else (peak, axis, z)
                            r = self.bits(q)
                            banned.extend((-self.bounded(q), -r[8+side], -r[i], -r[j+4]))
                        self.clause(*banned)
            for g in left:
                if g != x and not g & ~x:
                    self.restrict(point, (g, y, z), False)
            for g in right:
                if g != y and not g & ~y:
                    self.restrict(point, (x, g, z), False)
            for bit in edges(z):
                self.restrict(point, (x, y, z ^ bit), True)
        for z in range(all_on+1):
            for x in left:
                for pair in combinations(columns, 2):
                    self.clause(*(-self.cheap((x, y, z)) for y in pair))
            for y in right:
                self.clause(*(-self.cheap((x, y, z)) for x in rows))
            corners = [(x, y, z) for x, y in product(rows, columns)]
            if z == all_on:
                for q in corners:
                    self.clause(self.bounded(q))
                if k:
                    # Permute the compulsory singleton to the first place,
                    # the sole exceptional corner to the last.
                    for q in corners[:-1]:
                        self.clause(self.bits(q)[10])
                    self.clause(-self.bits(corners[-1])[10])
                    self.clause(-self.cheap(corners[-1]))
            else:
                # Induction on the number of available singleton permissions.
                self.clause(*(-self.bounded(q) for q in corners))

    def clause(self, *row):
        self.db.append(row)

    def var(self, key):
        return self.ids.setdefault(key, len(self.ids)+1)

    def cheap(self, p):
        return self.var((p, 'zero'))

    def bounded(self, p):
        return self.var((p, 'at most one'))

    def bits(self, p):
        return tuple(self.var((p, i)) for i in range(10+self.k))

    def restrict(self, u, v, single):
        def same(*guard):
            for p, q in zip(self.bits(u), self.bits(v), strict=True):
                self.clause(*guard, p, -q)
                self.clause(*guard, -p, q)
        if single:
            self.clause(-self.cheap(u), self.bounded(v))
            same(-self.cheap(u), self.cheap(v))
            same(-self.bounded(u), self.bounded(v))
        else:
            self.clause(-self.cheap(u), self.cheap(v))
            self.clause(-self.bounded(u), self.bounded(v))
            same(-self.cheap(u))
            same(-self.bounded(u), self.cheap(v))

    def verify(self, solver, directory):
        cnf, proof = directory/'grid.cnf', directory/'grid.lrat'
        data = ('p cnf %d %d\n' % (len(self.ids), len(self.db)) +
                ''.join(' '.join(map(str, row))+' 0\n' for row in self.db)).encode('ascii')
        cnf.write_bytes(data)
        result = subprocess.run([solver, '--plain', '--lrat', '--no-binary', str(cnf), str(proof)],
                                stdout=subprocess.DEVNULL)
        assert result.returncode == 20
        with proof.open() as stream:
            checked = verify_positive_lrat(self.db, stream)
        print('k, variables, clauses, checked RUP steps and hints, formula SHA-256',
              self.k, len(self.ids), len(self.db), *checked, sha256(data).hexdigest(), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions for the certificate checks.')
    geometry()
    checked_lifts()
    initial_control()
    bundled = Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical'
    solver = os.environ.get('CADICAL') or str(bundled if bundled.exists() else 'cadical')
    with TemporaryDirectory() as tmp:
        for k in range(5):
            TerminalGrid(k).verify(solver, Path(tmp))
        print('Only common losses for either setting of each internal 0800')
        for k in range(5):
            TerminalGrid(k, local_lift=True).verify(solver, Path(tmp))
