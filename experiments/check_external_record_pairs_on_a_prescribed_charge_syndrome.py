"""Sparse necessary equations for the cubic trials on the original label order.

Two clause records and one edge bit avoid both switches. The binary row test
uses all written blocks but keeps a column of the pair marginal formal.
A retained pair is inconclusive, except where an actual word is verified.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

from check_global_capacity_after_a_wrong_cubic_syndrome_pin import restrictions
from coprime_charges_on_the_protected_cubic_sat_syndrome import Sectors
from global_moment_test_for_a_prescribed_cubic_syndrome import reduce_binary, extend_binary


def cell(i):
    # Coordinate 0 (integer value 1) represents the nonzero diagonal vector.
    return 1 << (i+1)


def form(bits):
    r = 0
    for i in bits:
        r ^= cell(i)
    return r


class PairRows:
    def __init__(self, p, marker):
        n = self.n = p.n
        names = self.names = p.labels()
        self.rows = p.rows
        self.groups = [range(2*i, 2*i+2) for i in range(n)] + [
            range(2*n+7*i, 2*n+7*i+7) for i in range(len(p.rows))]
        forced, _ = restrictions(p.rows, [marker])
        self.fixed = {abs(x): int(x > 0) for x in forced}
        self.bad = defaultdict(int)
        self.basis = {}
        for group in self.groups:
            assert extend_binary(self.basis, [1 ^ form(group)])
            for x in names[group[0]]:
                for i in group:
                    self.bad[x, 1-names[i][x]] |= cell(i)
                # Reading x in a block must give the same pair row as x.
                if group.start >= 2*n:
                    eq = cell(2*x-1) ^ form(i for i in group if names[i][x])
                    assert extend_binary(self.basis, [eq])

        # A record with no possible extension to one more block has zero
        # pair row once the permanently forbidden records have zero slice.
        for i, r in enumerate(names):
            assignments = self.fixed | r
            clash = any(r[x] != self.fixed[x] for x in self.fixed.keys() & r.keys())
            if clash or any(all(assignments.get(abs(x)) == int(x < 0) for x in c)
                            for c in p.rows):
                assert extend_binary(self.basis, [cell(i)])

    def test(self, *selected, zero=()):
        basis = self.basis.copy()
        dead = 0
        physical = set(self.fixed)
        for i in selected:
            for item in self.names[i].items():
                dead |= self.bad[item]
                physical.add(item[0])
        for x in zero:
            dead |= self.bad[x, 0]
            physical.add(x)
        while dead:
            bit = dead & -dead
            if not extend_binary(basis, [bit]):
                return 'row'
            dead -= bit
        values = {j: reduce_binary(cell(2*j-1), basis) for j in range(1, self.n+1)}
        # Use only clauses touching a literal physically fixed in this
        # particular probe. A formal pair row alone does not do this.
        units = set()
        for c in self.rows:
            if not any(abs(x) in physical for x in c):
                continue
            if any(values[abs(x)] == int(x > 0) for x in c):
                continue
            unknown = [x for x in c if values[abs(x)] > 1]
            if not unknown or len(unknown) == 1 and -unknown[0] in units:
                return 'signed'
            if len(unknown) == 1:
                units.add(unknown[0])
        return 'keep'

    def record(self, j, a, b):
        # Use the unique satisfying label setting the two supplied bits.
        r, = [i for i in self.groups[self.n+j] if self.names[i][a] and self.names[i][b]]
        return r

    def probes(self, p, q, v):
        a, b = [p.real[q][i, v] for i in (0, 1)]
        other = p.real[q][2, 3]
        out = {}
        for x, y in product(range(q), repeat=2):
            j = next(j for j, c in enumerate(p.rows)
                     if -a[x] in c and -b[y] in c and -c[2] in other)
            r = self.record(j, a[x], b[y])
            assert not (set(self.names[r]) & set(p.toggle.values()))
            out[x, y] = r
        return out


def verify_local(p, m, q):
    # The sign proof uses only the local one-hot and last gate implications
    # below, in addition to the two sets of cross-clause probes.
    for sym in (p.real[q][0, 1], p.shift[q], *(p.real[q][i, v]
                                             for i, v in product((0, 1), (2, 3)))):
        assert (sym if q == 3 else sym+(3,)) in p.rows
        assert all((-a, -b, 3) in p.rows for a, b in combinations(sym, 2))
    for i in (0, 1):
        z = p.shift[q] if i == 0 else p.real[q][0, 1]
        a, b = [p.real[q][i, v][0] for v in (2, 3)]
        for x in z[1:]:
            j = p.rows.index((-x, -a, -b))
            assert m.names[2*x-2] == {x: 0}
            assert m.names[2*x-1] == {x: 1}
            assert m.names[2*x-2].items() <= m.names[m.record(j, a, b)].items()
    s = p.toggle[q]
    x, y = p.real[q][0, 1][0], p.shift[q][-1]
    j = p.rows.index((-s, -x, y))
    assert m.names[m.record(j, s, x)][y] == 1
    assert (-1, 6, 7) in p.rows and (-6, -7, 3) in p.rows
    assert {6, 7} == set(p.toggle.values())


def check(sign):
    p = Sectors(sign)
    genuine = p.total(0, (0,)*6, sign)
    assert p.is_word(genuine)
    m = PairRows(p, -2 if sign else 2)
    real = PairRows(p, 2 if sign else -2)
    assert m.fixed == {1: 1, 2: 1-sign, 3: 0, 4: 0, 5: 0}
    assert real.fixed == {2: sign, 3: 0, 4: 0, 5: 0}
    for q in (2, 3):
        verify_local(p, m, q)
        a, b = [m.probes(p, q, v) for v in (2, 3)]
        assert all(m.test(i) == 'keep' for i in (*a.values(), *b.values()))
        for group in (a, b):
            for i, j in combinations(group.values(), 2):
                assert m.test(i, j) != 'keep'
        trace = Counter()
        for (ab, i), (cd, j) in product(a.items(), b.items()):
            # Use the full three-position test. On the actual row order,
            # b+d is the value of the 01 edge required at vertex one.
            x01 = p.real[q][0, 1][(ab[1]+cd[1]) % q]
            assert x01 not in p.toggle.values()
            trial = m.test(i, j), m.test(i, j, 2*x01-1), m.test(i, j, zero=(x01,))
            trace[trial] += 1
            assert ('keep' in trial[1:]) == (ab+cd == (0, 0, 0, 0))
        x, y = a[0, 0], b[0, 0]
        assert real.test(x, y) == 'keep'
        assert all(m.names[i].items() <= genuine.items() for i in (x, y))
        assert trace == Counter({('row', 'row', 'row'): q**4-q**3,
                                 ('keep', 'signed', 'row'): q**3-1,
                                 ('keep', 'keep', 'row'): 1})
        print("marker, mode, zero tags, double and both triple probes", sign, q, x, y, trace)
    return len(m.names)


def slack(labels):
    # Bounds in units of gamma on one minus a high diagonal, or a low
    # diagonal itself. q = 3 controls both cases.
    symbol_sum = 4
    pair_sum = symbol_sum + 1
    record_sum = 1+9+pair_sum
    zero_pair = 1+2*pair_sum+record_sum
    zero_tag = 2*zero_pair+4
    exterior = zero_tag+2
    two_ones = exterior+2*(exterior+2)-1
    bad_port = two_ones+2
    real_zero = 2*bad_port
    active_and_zero = bad_port+2
    toggle = 2*active_and_zero+real_zero+3
    assert (pair_sum, record_sum, zero_pair, zero_tag) == (5, 15, 26, 56)
    assert (exterior, two_ones, bad_port, toggle) == (58, 177, 179, 723)
    assert 2*toggle < 2*(labels+1)**2
    print("switch sum bound and inverse tolerance", 2*toggle, 2*(labels+1)**2)


def countercontrol():
    # The uniform signed binary mass on the seven satisfying ternary
    # assignments mimics the missing 000 assignment through degree two.
    words = list(product(range(2), repeat=3))[1:]
    for sites in [(), (0,), (1,), (2,), (0, 1), (0, 2), (1, 2)]:
        assert sum(all(w[i] for i in sites) for w in words) % 2 == int(not sites)
    # After a direct third literal is fixed false the mimic disappears.
    cut = [w for w in words if w[2] == 0]
    for bits in product(range(2), repeat=len(cut)):
        if sum(bits) % 2:
            assert any(sum(b*all(w[i] for i in sites) for b, w in zip(bits, cut)) % 2
                       for sites in ((0,), (1,), (0, 1)))


if __name__ == '__main__':
    countercontrol()
    for forced in (0, 1):
        n = check(forced)
    slack(n)
