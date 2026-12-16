"""A tautological AND/OR circuit on the full signed SAT permission vector.

Each code coordinate has a mandatory name. Tags are compulsory clauses on
one of two triples. The exact small circuit uses Reed-Solomon evaluations
directly, with every intermediate gate and its dual charged separately.
"""

from array import array
from itertools import combinations
from math import comb
from random import Random

from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)


def bits(x, count):
    return [x >> i & 1 for i in range(count)]


def integer(seq):
    return sum(v << i for i, v in enumerate(seq))


def mult(x, y, q):
    f = {256: 0x11B, 512: 0x211}[q]
    a = 0
    while y:
        if y & 1:
            a ^= x
        x <<= 1
        if x & q:
            x ^= f
        y >>= 1
    return a


def check_field(q):
    # Every nonzero residue is a unit.
    for x in range(1, q):
        a = 1
        for _ in range(q - 1):
            a = mult(a, x, q)
        assert a == 1


class Gates:
    """One ordered pair records a binary AND and the complementary OR."""

    def __init__(self, n):
        self.offset = 2 * n + 2
        self.left = array("I")
        self.right = array("I")
        self.X = list(range(2, self.offset, 2))

    def both(self, a, b):
        j = self.offset + 2 * len(self.left)
        self.left.append(a)
        self.right.append(b)
        return j

    def either(self, a, b):
        return self.both(a ^ 1, b ^ 1) ^ 1

    def xor(self, a, b):
        return self.either(self.both(a, b ^ 1), self.both(a ^ 1, b))

    def mux(self, c, yes, no):
        return self.either(self.both(c, yes), self.both(c ^ 1, no))

    def fold(self, f, items):
        it = iter(items)
        result = next(it)
        for a in it:
            result = f(result, a)
        return result

    def all(self, items):
        return self.fold(self.both, items)

    def any(self, items):
        return self.fold(self.either, items)

    def symbols(self, vector):
        # Least significant bit first. Build a prefix tree.
        layer = [vector[0] ^ 1, vector[0]]
        for z in vector[1:]:
            layer = [self.both(prev, lit) for lit in (z ^ 1, z) for prev in layer]
        return layer

    def evaluate(self, rows):
        U = (1 << len(rows)) - 1
        table = [0, U]
        for col in zip(*rows, strict=True):
            z = integer(col)
            table.extend((z, z ^ U))
        assert len(table) == self.offset
        for i, j in zip(self.left, self.right, strict=True):
            z = table[i] & table[j]
            table.extend((z, z ^ U))
        return table

    def reachable(self, root, table=None):
        """With a table take both inputs at true ANDs and all true OR options."""
        used = bytearray(self.offset + 2 * len(self.left))
        used[root] = 1
        for i in range(len(used) - 1, self.offset - 1, -1):
            if not used[i]:
                continue
            g, s = divmod(i - self.offset, 2)
            if table is not None:
                assert table[i] & 1
            for u in (self.left[g] ^ s, self.right[g] ^ s):
                if table is None or table[u] & 1:
                    used[u] = 1
                else:
                    assert s
        return used


class Layout:
    def __init__(self, v, b):
        self.v, self.b = v, b
        self.n = 8 * comb(v, 3)
        self.t = (b - 1).bit_length()
        self.m = 8 + self.t + v
        assert 16 * self.m <= self.n
        self.off = [0, 8 * self.m]
        self.scopes = list(combinations(range(v), 3))
        for j in range(self.n):
            assert permission_index(v, decode_corner(v, j)) == j

    def forced(self, w):
        return [
            8 * i + integer([1 - w[x] for x in reversed(s)])
            for i, s in enumerate(self.scopes)
        ]

    def verify(self, x, w):
        return all(
            any((lit > 0) == bool(w[abs(lit) - 1]) for lit in decode_corner(self.v, j))
            for j, z in enumerate(x)
            if not z
        )

    def alias(self, x, j, w):
        s = self.off[j % 2]
        data = [0] * 8 + bits(j, self.t) + list(w)
        for pos in self.forced(w)[s // 8 : s // 8 + self.m]:
            assert x[pos]
            data.extend(x[pos ^ h] for h in range(1, 8))
        assert len(data) == 8 * self.m
        return x[:s] + data + x[s + len(data) :]

    def read(self, y):
        erasures = [s for s in self.off if not any(y[s : s + 8])]
        if not erasures:
            return None, y, None
        if len(erasures) > 1:
            return None, None, None
        s = erasures[0]
        j = integer(y[s + 8 : s + 8 + self.t])
        if j >= self.b or self.off[j % 2] != s:
            return None, None, None
        w = y[s + 8 + self.t : s + self.m]
        z = y.copy()
        for i, p in enumerate(self.forced(w)[s // 8 : s // 8 + self.m]):
            z[p] = 1
            for h in range(1, 8):
                z[p ^ h] = y[s + self.m + 7 * i + h - 1]
        return j, z, w

    def circuit(self, D, j):
        X = D.X
        s = self.off[j % 2]
        other = self.off[1 - j % 2]
        live = D.any(X[s : s + 8])
        normal = D.any(X[other : other + 8])
        tag = D.all(
            [live ^ 1] + [X[s + 8 + i] ^ (1 - z) for i, z in enumerate(bits(j, self.t))]
        )
        w = X[s + 8 + self.t : s + self.m]
        z = X.copy()
        checks = []
        for i, scope in enumerate(self.scopes):
            mask = [w[k] ^ 1 for k in reversed(scope)]
            if s // 8 <= i < s // 8 + self.m:
                u = s + self.m + 7 * (i - s // 8)
                vals = [1] + X[u : u + 7]
                for l, m in enumerate(mask):
                    vals = [D.mux(m, vals[k ^ (1 << l)], vals[k]) for k in range(8)]
                for k in range(8):
                    z[8 * i + k] = D.mux(tag, vals[k], X[8 * i + k])
            else:
                eq = D.symbols(mask)
                checks.append(D.any(D.both(e, X[8 * i + k]) for k, e in enumerate(eq)))
        verify = D.all(checks)
        ok = D.all(
            [D.either(live, tag), normal, D.either(tag ^ 1, D.both(tag, verify))]
        )
        return ok, z


def coefficients(p, n, a):
    # Binary matrix for evaluating degree < ceil(n/p) over GF(2^p).
    q = 1 << p
    rows = [0] * p
    power = 1
    for start in range(0, n, p):
        for j in range(min(p, n - start)):
            for k, z in enumerate(bits(mult(1 << j, power, q), p)):
                rows[k] |= z << (start + j)
        power = mult(power, a, q)
    return rows


def prepare(D, z):
    out = []
    for start in range(0, len(z), 5):
        tbl = [0]
        for gate in z[start : start + 5]:
            tbl += [gate] + [D.xor(gate, old) for old in tbl[1:]]
        out.append(tbl)
    return out


def symbol(D, parts, forms):
    return [
        D.fold(
            D.xor,
            (tbl[j] for i, tbl in enumerate(parts) if (j := (form >> (5 * i)) & 31)),
        )
        for form in forms
    ]


def marked(P, D, p, L):
    assert P.b * L <= 1 << p
    indicators = []
    checks = []
    views = []
    for j in range(P.b):
        ok, z = P.circuit(D, j)
        views.append((ok, z))
        parts = prepare(D, z)
        for a in range(j * L, (j + 1) * L):
            vals = symbol(D, parts, coefficients(p, P.n, a))
            block = [D.both(ok, h) for h in D.symbols(vals)]
            indicators.append(block)
            checks.append(D.either(ok ^ 1, D.any(block)))
    return D.all(checks), indicators, views


def evaluate_word(x, p, a):
    result = 0
    for start in reversed(range(0, len(x), p)):
        result = mult(a, result, 1 << p) ^ integer(x[start : start + p])
    return result


def collapse(P, x, p):
    # Overwrite disjoint triples avoiding both markers.
    # Include a singleton in each block so the entire complementary
    # multiplexer in the other block is unchanged at some negative.
    first = [s + 8 for s in P.off]
    bases = (
        first + [8 * i for i in range(P.n // 8) if 8 * i not in P.off + first][: p - 1]
    )
    assert len(bases) == p + 1
    rows = []
    for r in range(1, 1 << len(bases)):
        y = x.copy()
        for i, s in enumerate(bases):
            if (r >> i) & 1:
                y[s : s + 8] = [0] * 8
        rows.append(y)
    return rows


def column(table, g, j):
    return (table[g] >> j) & 1


def replay(b, A, p):
    P = Layout(7, b)
    D = Gates(P.n)
    K = (P.n + p - 1) // p
    L = 2 * A * K
    check_field(1 << p)
    root, indicators, views = marked(P, D, p, L)
    rng = Random(20261216 + b)
    w = bits(53, P.v)
    x = [int(rng.randrange(7) == 0) for _ in range(P.n)]
    for i in P.forced(w):
        x[i] = 1
    assert [u for u in range(1 << P.v) if P.verify(x, bits(u, P.v))] == [53]
    tags = [P.alias(x, j, w) for j in range(b)]
    longer = collapse(P, x, p)
    # Change the witness of each tag, then change a free bit of its
    # decoded word without changing the witness.
    edits = []
    for j, y in enumerate(tags):
        z = y.copy()
        s = P.off[j % 2]
        z[s + 8 + P.t] ^= 1
        edits.append(z)
        h = y.copy()
        h[s + P.m] ^= 1
        edits.append(h)
    rows = [x] + tags + longer + edits
    assert len({integer(y) for y in rows}) == len(rows)
    # Every negative requires all eight clauses on some actual triple.
    assert all(any(not any(y[i : i + 8]) for i in range(0, P.n, 8)) for y in rows[1:])
    table = D.evaluate(rows)
    assert table[root] == (1 << len(rows)) - 1
    for j, (ok, z) in enumerate(views):
        for i, y in enumerate(rows):
            t, r, u = P.read(y)
            if t is None:
                assert r == y
            if t is None or t == j:
                assert [column(table, g, i) for g in z] == r
            valid = t is None or (t == j and P.verify(r, u))
            assert bool(column(table, ok, i)) == valid
    live = D.reachable(root)
    used = D.reachable(root, table)
    cert = [g for g, bit in enumerate(used) if bit]
    required = []
    for a, choices in enumerate(indicators):
        h = evaluate_word(x, p, a)
        assert [k for k, u in enumerate(choices) if used[u]] == [h]
        required.append(choices[h])
    assert len(set(required)) == b * L
    small = ((1 << b) - 1) << 1
    larger = ((1 << len(longer)) - 1) << (1 + b)
    for M in [small, larger]:
        assert all(table[g] & M for g in cert)
    for j in range(b):
        rest = small ^ (1 << (j + 1))
        assert sum(not table[g] & rest for g in required) == L
    for j, y in enumerate(tags):
        assert P.read(y) == (j, x, w)
        assert [column(table, g, j + 1) for g in required] == [
            int(a // L == j) for a in range(b * L)
        ]
    # Nonalias and invalid-alias support per negative is strictly below K.
    heavy = max(
        sum(column(table, g, i) for g in required) for i in range(1 + b, len(rows))
    )
    assert heavy < K
    print(
        "variables, permissions, blocks, factor, field, indicators",
        P.v,
        P.n,
        b,
        A,
        1 << p,
        len(required),
    )
    print(
        "gates allocated, reachable, proof union including sources",
        2 * len(D.left),
        sum(live[D.offset :]),
        len(cert),
    )
    print(
        "support sizes, peak of other rows, threshold, invalid edits",
        len(tags),
        len(longer),
        heavy,
        K,
        len(edits),
    )


if __name__ == "__main__":
    replay(3, 1, 8)
    replay(4, 2, 9)
