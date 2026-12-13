"""Local GF(2) projection on the literal 114-variable coprime charge inputs.

No tensor-row reader is imported. Exclude a pair only by inconsistent
necessary equations on the singles and the observed variable pairs.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from coprime_charges_on_the_protected_cubic_sat_syndrome import Sectors


def vect(x):
    return x + tuple(i * j for i, j in combinations(x, 2))


def key(w):
    return sum(x << i for i, x in enumerate(w))


@lru_cache(None)
def image(good):
    # Mask bits 0..6 are total, singles and pairs. Each allowed record
    # contributes zero or one. Return only the affine slice of total one.
    local = {0}
    for w in good:
        t = 1 + 2 * key(vect(w))
        local |= {x ^ t for x in local}
    return tuple(sorted(i >> 1 for i in local if i % 2))


@lru_cache(None)
def equations(coord, good):
    fiber = image(good)
    if not fiber:
        return (1,)
    out = []
    for k in range(1, 64):
        if all((k & (r ^ fiber[0])).bit_count() % 2 == 0 for r in fiber):
            rhs = (k & fiber[0]).bit_count() % 2
            out.append(rhs + sum(t for i, t in enumerate(coord) if k >> i & 1))
    return tuple(out)


def satisfied(c, d):
    return any(d.get(abs(i)) == int(i > 0) for i in c)


def level(d, rows):
    # 2 = no extension across one block, 1 = conflicting units from
    # two blocks, 0 = neither reason. A positive record would kill
    # every conflicting pair row in every block at once.
    units = set()
    for c in rows:
        if satisfied(c, d):
            continue
        rem = [z for z in c if abs(z) not in d]
        if not rem:
            return 2
        if len(rem) == 1:
            units.add(rem[0])
    return int(any(-i in units for i in units))


def consistent(expressions):
    basis = {}
    for v in expressions:
        while v > 1:
            rest = v & ~1
            pivot = rest & -rest
            if pivot not in basis:
                basis[pivot] = v
                break
            v ^= basis[pivot]
        if v == 1:
            return False
    return True


class Local:
    def __init__(self, rows, wrong):
        self.rows = rows
        n = max(abs(i) for c in rows for i in c)
        assert n == 114 and len(rows) == 237
        self.labels = [{x: a} for x in range(1, n + 1) for a in range(2)]
        self.first = []
        self.cells = []
        coord = {v: 1 << v for v in range(1, n + 1)}
        # The wrong marker is tried once. The seven constant clauses
        # are on a common triple, so are all valid on each surviving probe.
        ok = []
        for z in product(range(2), repeat=3):
            d = dict(zip((3, 4, 5), z))
            if all(satisfied(c, d) for c in rows[:7]):
                ok.append(d)
        assert ok == [{3: 0, 4: 0, 5: 0}]
        self.pins = ok[0] | {2: wrong}
        assert rows[7] == (1, 2 if not wrong else -2, 3)
        self.pins[1] = 1
        assert (-1, 6, 7) in rows and (-6, -7, 3) in rows
        self.level = {}
        for c in rows:
            xyz = tuple(sorted(map(abs, c)))
            assert len(set(xyz)) == 3
            var = xyz + tuple(combinations(xyz, 2))
            for t in var[3:]:
                if t not in coord:
                    coord[t] = 2 << len(coord)
            words = []
            self.first.append(len(self.labels))
            for w in product(range(2), repeat=3):
                d = dict(zip(xyz, w))
                if not satisfied(c, d):
                    continue
                i = len(self.labels)
                self.labels.append(d)
                if any(d.get(x, b) != b for x, b in self.pins.items()):
                    lev = 2
                else:
                    lev = level(self.pins | d, rows)
                self.level[i] = lev
                words.append((w, lev))
            assert len(words) == 7
            self.cells.append((xyz, tuple(coord[t] for t in var), tuple(words)))
        self.pairs = {pair: bit for pair, bit in coord.items() if isinstance(pair, tuple)}

    def records(self, c):
        i = self.first[self.rows.index(c)]
        return range(i, i + 7)

    def tag(self, c, i, j):
        v, = [x for x in self.records(c) if self.labels[x][i] and self.labels[x][j]]
        return v

    def test(self, tags, pin=None, *, zero_rows=True, singletons=False):
        forced = self.pins.copy()
        for r in tags:
            for x, b in self.labels[r].items():
                if forced.setdefault(x, b) != b:
                    return False
        if pin:
            x, b = pin
            if forced.setdefault(x, b) != b:
                return False
        zero = set()
        eq = []
        for xyz, coord, words in self.cells:
            good = tuple(w for w, lev in words if lev < 2 - int(singletons) and
                         all(forced.get(i, t) == t for i, t in zip(xyz, w)))
            eq.extend(equations(coord, good))
            if zero_rows:
                for i, x in enumerate(xyz):
                    if all(w[i] == 0 for w in good):
                        zero.add(x)
        eq.extend(bit for pair, bit in self.pairs.items() if zero.intersection(pair))
        return consistent(eq)


def literal_geometry(a, q):
    # Recover the two ordered sets of seven one-hot alphabets by their
    # clauses. The first six are printed in increasing edge order.
    rows = a.rows
    groups = [c[:q] for c in rows if min(c[:q]) >= 8 and c[q:] == (3,) * (3 - q)]
    assert len(groups) == 7
    for g in groups:
        assert all((-x, -y, 3) in rows for x, y in combinations(g, 2))
    edges = tuple(combinations(range(4), 2))
    e = dict(zip(edges, groups[:-1], strict=True))
    y = groups[-1]
    s, = [t for t in (6, 7) if all((t, g[0], 3) in rows for g in e.values())]
    missing = []
    for r, x in enumerate(e[0, 1]):
        assert (s, -x, y[r]) in rows
        c = (-s, -x, y[r - 1])
        bad = [i for i in a.records(c) if a.labels[i][s] == 0 and a.labels[i][x] == int(r != 0)]
        assert len(bad) == 2 and all(a.level[i] > 0 for i in bad)
        missing.append((bad[0], a.level[bad[0]]))
    assert a.labels[a.tag((-s, -e[0, 1][0], y[-1]), s, e[0, 1][0])][y[-1]] == 1
    maps = []
    for v in range(4):
        axes = [ij for ij in edges if v in ij]
        ports = [y if v == 0 and ij == (0, 1) else e[ij] for ij in axes]
        for abc in product(range(q), repeat=3):
            c = tuple(-g[b] for b, g in zip(abc, ports))
            signed = sum(b if ij[0] == v else -b for ij, b in zip(axes, abc))
            assert (c in rows) == bool(signed % q)
        if v < 2:
            for x in ports[0][1:]:
                i, j = ports[1][0], ports[2][0]
                assert a.labels[a.tag((-x, -i, -j), i, j)][x] == 0
        else:
            tags = {}
            for i, j in product(range(q), repeat=2):
                x, z = ports[0][i], ports[1][j]
                c = next(t for t in rows if t[:2] == (-x, -z) and -t[2] in ports[2])
                r = a.tag(c, x, z)
                assert not a.level[r] and not set(a.labels[r]).intersection((6, 7))
                tags[i, j] = r
            maps.append(tags)
    return e, y, s, maps, missing


def trace(a, q):
    e, _, _, (left, right), missing = literal_geometry(a, q)
    for g in (left, right):
        assert all(a.test([i], singletons=True) for i in g.values())
        assert all(not a.test([i, j]) for i, j in combinations(g.values(), 2))
    out = Counter()
    for ((x, y0), u), ((z, w), v) in product(left.items(), right.items()):
        probe = e[0, 1][(y0 + w) % q]
        assert probe not in (6, 7)
        tags = (u, v)
        raw = a.test(tags, (probe, 1), zero_rows=False)
        both = a.test(tags)
        zero = a.test(tags, (probe, 0))
        one = a.test(tags, (probe, 1))
        strong = a.test(tags, singletons=True)
        clean = (x, y0, z, w) == (0, 0, 0, 0)
        assert not zero and one == clean and strong == clean
        out[raw, both, zero, one, strong] += 1
    counts = tuple(sum(n for bits, n in out.items() if bits[i]) for i in range(5))
    assert counts == {2: (4, 5, 0, 1, 1), 3: (18, 19, 0, 1, 1)}[q]
    print(q, 'survivors', counts)
    print(q, 'missing shift records with level', missing, 'zero tags', left[0, 0], right[0, 0], out)
    return left[0, 0], right[0, 0]


def check(sign):
    p = Sectors(sign)
    a = Local(tuple(p.rows), 1 - sign)
    assert a.labels == p.labels() and len(a.labels) == 1887
    word = {x: 0 for x in range(1, 115)}
    word[2] = sign
    print('orientation', sign)
    zero = []
    for q in (2, 3):
        e, y, _, _, _ = literal_geometry(a, q)
        for g in [*e.values(), y]:
            word[g[0]] = 1
        zero += list(trace(a, q))
    assert zero == [542, 570, 1130, 1256]
    assert all(satisfied(c, word) for c in p.rows)
    assert all(a.labels[i].items() <= word.items() for i in zero)


def control():
    cube = tuple(product(range(2), repeat=3))
    for w in cube:
        good = tuple(t for t in cube if t != w)
        target = key(vect(w))
        fake = tuple(sum(vect(t)[j] for t in good) % 2 for j in range(6))
        assert fake == vect(w)
        assert len(image(good)) == 64
        assert all(target not in image(tuple(t for t in good if t != u)) for u in good)
    print("All eight missing words and each of 56 single-record deletions checked.")


if __name__ == "__main__":
    control()
    for sign in (0, 1):
        check(sign)
    bounds = []
    for q in (2, 3):
        limit = 14 + 9 * (2 + q) + 3 * (2 + q * q)
        bounds.append((q - 1) * limit + 2 * (limit + 2) + 3)
    assert bounds == [211, 375] and sum(bounds) < 1446 < 2 * (1887 + 1)**2
    print('switch costs', bounds, 'sum', sum(bounds), 'inverse slack', 2 * (1887 + 1)**2)
