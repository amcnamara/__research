"""Suffix tests for a second public threshold on a rational matrix product.

All factors are real integers up to global normalization in these fixtures.
Nothing in the reader needs the truth table or the hidden checked word.
"""
from fractions import Fraction as F
from random import Random
import sys

from sampling_dense_quadratic_signs_with_few_real_directions import (
    Diagram, independent_panels, polar, rank, verifier,
)
from quantum_source_fingerprint import fwht


def transpose(a):
    return [list(x) for x in zip(*a)]


def mul(a, b):
    assert len(a[0]) == len(b)
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def add(a, b):
    return [[x+y for x, y in zip(r, s)] for r, s in zip(a, b)]


def neg(a):
    return [[-x for x in r] for r in a]


def advance(e, a):
    return mul(transpose(a), mul(e, a))


def trace(a, b):
    # Here both matrices are symmetric.
    return sum(x*y for u, v in zip(a, b) for x, y in zip(u, v))


def inverse(a):
    n = len(a)
    tab = [list(map(F, row))+[F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        j = next(j for j in range(i, n) if tab[j][i])
        tab[i], tab[j] = tab[j], tab[i]
        tab[i] = [x/tab[i][i] for x in tab[i]]
        for j in range(n):
            if i != j:
                tab[j] = [x-tab[j][i]*y for x, y in zip(tab[j], tab[i])]
    return [r[n:] for r in tab]


class State:
    def __init__(self, pairs):
        self.n, self.pairs = len(pairs), pairs
        self.l = [[[1]]]
        for a, b in pairs:
            self.l.append(add(advance(self.l[-1], a), advance(self.l[-1], b)))
        self.r = [None]*self.n+[[[1]]]
        for i in reversed(range(self.n)):
            a, b = pairs[i]
            self.r[i] = add(advance(self.r[i+1], transpose(a)),
                            advance(self.r[i+1], transpose(b)))
        self.norm = self.l[-1][0][0]
        assert self.norm > 0 and all(trace(l, r) == self.norm for l, r in zip(self.l, self.r))
        self.bond = max(map(len, self.l))

    def amplitude(self, x):
        val = [[1]]
        for i, ab in enumerate(self.pairs):
            val = mul(val, ab[x >> i & 1])
        return val[0][0]

    def support(self, j):
        # Compute an actual row-space basis, even for redundant bonds.
        e, r = self.l[j], self.r[j]
        g = mul(mul(e, r), e)
        keep = []
        for i in range(len(g)):
            ids = keep+[i]
            if rank([[g[x][y] for y in ids] for x in ids]) == len(ids):
                keep = ids
        a = [e[i] for i in keep]
        b = mul(mul(a, r), transpose(a))
        proj = mul(transpose(a), mul(inverse(b), a))
        assert trace(proj, r) == len(keep)
        return proj

    def distribution(self, j, e, limit=None):
        """Pruned enumeration. Return None after limit+1 nonzero leaves."""
        norm = trace(e, self.r[j])
        out, stack = {}, [(j, e, 0)]
        while stack:
            i, mat, y = stack.pop()
            if i == self.n:
                out[y] = F(mat[0][0], norm)
                if limit is not None and len(out) > limit:
                    return None
                continue
            for b, factor in enumerate(self.pairs[i]):
                g = advance(mat, factor)
                w = trace(g, self.r[i+1])
                assert w >= 0
                if w:
                    stack.append((i+1, g, y | (b << i)))
        assert sum(out.values()) == 1
        return out

    def quantile(self, j, e, u):
        """u is a fraction of total mass. All cut tests are exact."""
        z, goal = 0, u*trace(e, self.r[j])
        for i in range(j, self.n):
            a, b = self.pairs[i]
            left = advance(e, a)
            m = trace(left, self.r[i+1])
            if goal < m:
                e = left
            else:
                goal -= m
                e = advance(e, b)
                z |= 1 << i
        assert 0 <= goal < e[0][0]
        return z

    def panels(self, kind, count, seed=27, *, enumerate_small=False, bits=64):
        rng = Random(seed)
        for j in range(1, self.n+1):
            e = self.support(j) if kind == "support" else self.l[j]
            if enumerate_small:
                exact = self.distribution(j, e, count)
                if exact is not None:
                    yield tuple(exact)
                    continue
            yield tuple(sorted({self.quantile(j, e, F(2*rng.getrandbits(bits)+1, 2 << bits))
                                for _ in range(count)}))

    def hadamard(self, length):
        return State([(add(a, b), add(a, neg(b))) if i < length else (a, b)
                      for i, (a, b) in enumerate(self.pairs)])

    def phase(self, d):
        assert len(d.layers) == self.n
        result = []
        for i, ((a, b), layer) in enumerate(zip(self.pairs, d.layers)):
            final = i+1 == self.n
            cols = 1 if final else len(d.layers[i+1])
            pair = []
            for bit, old in enumerate((a, b)):
                mat = []
                for steps in layer:
                    target = steps[bit]
                    scale = d.output[target] if final else 1
                    for row in old:
                        v = [0]*(cols*len(row))
                        offset = 0 if final else target*len(row)
                        v[offset:offset+len(row)] = [scale*z for z in row]
                        mat.append(v)
                pair.append(mat)
            result.append(tuple(pair))
        return State(result)


def cat(n, a, b):
    mid = ([[1, 0], [0, 0]], [[0, 0], [0, 1]])
    return State([([[a, 0]], [[0, b]])]+[mid]*(n-2)+[([[1], [0]], [[0], [1]])])


def isolated(n, target):
    v = [1-2*((target >> i) & 1) for i in range(n)]
    return polar(n, [(-1, v)], [-2*n*z for z in v], 3*n*n-1)


def positive_all_ones(n):
    return polar(n, [(1, [-1]*n)], [-2*n]*n, -3*n*n)


def score(distribution, files):
    return [sum((v for y, v in distribution.items()
                 if (34 ^ (y & 63) ^ (y >> 6 & 63)) in valid), F(0)) for valid in files]


def check_cat(files):
    n = 12
    for a in (1, 4096):
        incoming = cat(n, a, 1)
        for j in range(1, n):
            tail = (1 << n)-(1 << j)
            support = incoming.support(j)
            assert incoming.distribution(j, support) == {0: F(1, 2), tail: F(1, 2)}
            assert incoming.distribution(j, incoming.l[j]) == {0: F(a*a, 1+a*a), tail: F(1, 1+a*a)}
        f = positive_all_ones(n)
        assert [i for i in range(1 << n) if f(i) > 0] == [4095]
        expected = {i: F((a-(-1)**i.bit_count())**2, (a*a+1) << n) for i in range(4096)}
        for kind in ("uniform", "support", "marginal"):
            panels = (independent_panels(n, 64, Random(27), False) if kind == "uniform"
                      else incoming.panels(kind, 64))
            d = Diagram(n, f, panels)
            good = kind == "support" or (kind == "marginal" and a == 1)
            assert (d.sign(4095) > 0) == good
            outgoing = incoming.phase(d).hadamard(n)
            dist = outgoing.distribution(0, [[1]])
            err = sum(abs(dist.get(i, 0)-p) for i, p in expected.items())/2
            assert err == (0 if good else F(2*a, 1+a*a))
            hits = score(dist, files)
            if a == 1:
                assert hits == ([F(1, 32), F(1, 16), 0] if good else [0]*3)
            print("cat", a, kind, max(d.widths), "TV", err, *hits, flush=True)

    # The Schmidt support, unlike the stored bond, ignores unreachable rows.
    lo = State([([[1, 0]], [[1, 0]]), ([[1], [0]], [[0], [1]])])
    assert lo.distribution(1, lo.support(1)) == {0: 1}


def two_phases(files):
    n = 12
    uniform = State([([[1]], [[1]])]*n)
    f = polar(n, [(-1, [-1000, -1000]+[1]*10)], [4000000, 4000000]+[-4000]*10, 5000000)
    g = isolated(n, 1)
    assert all(f(i) == (-1 if i % 4 == 3 else 1) for i in range(1 << n))
    assert [i for i in range(1 << n) if g(i) < 0] == [1]
    assert f.width == g.width == 1
    a = Diagram(n, f, independent_panels(n, 64, Random(27), False))
    assert all(f(i) == a.sign(i) for i in range(1 << n))
    incoming = uniform.phase(a).hadamard(n)
    support = incoming.distribution(0, [[1]])
    assert support == {i: F(1, 4) for i in range(4)}
    direct = fwht(f(i) for i in range(1 << n))
    assert all(incoming.amplitude(i) == direct[i] for i in (0, 1, 2, 3))
    assert fwht(direct[i]*g(i) for i in range(4)) == [0, 8192, 0, 0]
    for kind in ("uniform", "support", "marginal", "pruned"):
        if kind == "uniform":
            panels = independent_panels(n, 64, Random(27), False)
        else:
            panels = incoming.panels(kind, 64, enumerate_small=(kind == "pruned"))
        b = Diagram(n, g, panels)
        outgoing = incoming.phase(b).hadamard(2)
        law = outgoing.distribution(0, [[1]])
        ok = kind != "uniform"
        assert law == ({1: 1} if ok else support)
        for i, word in enumerate((0, 2, 1, 3)):  # first site is the low bit
            assert outgoing.quantile(0, [[1]], F(2*i+1, 8)) == (1 if ok else word)
        hits = score(law, files)
        assert hits == ([1, 1, 0] if ok else [F(1, 4), F(1, 4), 0])
        print("two phases", kind, incoming.bond, outgoing.bond, *hits, flush=True)


if __name__ == "__main__":
    files = verifier("--physical" in sys.argv)
    two_phases(files)
    check_cat(files)
