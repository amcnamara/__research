"""Deduce a missing colour while retaining just the first signed request.

The local matrices use genuine link indicators, with the zeroth option
removed by the link total. No jump, product, or flux variable is added.
All monomials are formal, including all squares and cubes. The two
three-cell repetitions certify arbitrary separation on this family.
"""

from collections import Counter
from itertools import combinations
from itertools import combinations_with_replacement as cwr
from random import Random

import numpy as np
from checking_all_projections_of_two_separate_ternary_pins import (
    force,
    pins,
    printed_rows,
    score,
    separated,
    transformed,
)
from importing_individual_totals_on_a_signed_cubic_colour_pin import requested_index
from keeping_a_second_exterior_reading_on_a_short_ternary_cycle import read as both
from keeping_the_first_ternary_reading_without_the_second_pin import masks
from rainbow_matchings_in_the_compact_sat_source import RainbowSource
from refuting_a_separated_pair_of_ternary_readings import charts
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure,
    buckets,
    packedadd,
    reduce_affine,
)
from ternary_cubic_closure_after_the_signed_choice_totals import both as products


def cut(d):
    return [m for k in range(4) for m in cwr(range(d), k)]


def pivot(tab, p):
    # Each pair of bit masks records coefficients 1,2. Pivots are one-based.
    a, b = p
    while True:
        i, j = a.bit_length(), b.bit_length()
        h = max(i, j)
        if h not in tab:
            break
        v = tab[h]
        a, b = packedadd((a, b), v[::-1] if i > j else v)
    return h, (a, b) if i > j else (b, a)


def linear(rows):
    B = {}
    for p in rows:
        k, u = pivot(B, p)
        if k:
            B[k] = u
    return B


class Block:
    def __init__(self):
        self.r = 16
        self.M = cut(self.r)
        self.pos = {m: i for i, m in enumerate(self.M)}
        # Higher columns have higher degree. These are exactly the rows
        # we can multiply by every coordinate while remaining cubic.
        self.low = self.pos[0, 0, 0]
        self.mul = [
            tuple(1 << self.pos[tuple(sorted(m + (i,)))] for i in range(self.r))
            for m in self.M[: self.low]
        ]
        self.outlist = sorted(self.M, key=lambda m: any(j >= 10 for j in m))
        self.order = {t: i for i, t in enumerate(self.outlist)}
        self.change = [1 << self.order[m] for m in self.M]
        self.B = cut(10)
        # Slot order t,Y,b[i-1],a[i],b[i],b[i-2],a[i-1],w.
        # A reverse step swaps the departing and incoming separators.
        self.mapping = [0, 1, 5, 6, 2]
        self.enter = [
            1 << self.pos[tuple(sorted(2 * self.mapping[i // 2] + i % 2 for i in m))]
            for m in self.B
        ]
        self.revmap = [0, 1, 2, 3, 4]
        self.swap = [0, 1, 4, 5, 6, 2, 3, 7]
        self.dech = [
            1 << self.pos[tuple(sorted(2 * self.revmap[i // 2] + i % 2 for i in m))]
            for m in self.B
        ]
        self.flip = [
            1 << self.pos[tuple(sorted(2 * self.swap[i // 2] + i % 2 for i in m))]
            for m in self.M
        ]
        assert len(self.M) == 969 and len(self.B) == 286
        self.id = np.eye(self.r + 1, dtype=int)
        self.c = self.id[-1]

    def move(self, p, X):
        # Every map here is injective on the monomial list.
        a, b = p

        def one(w):
            s = 0
            while w:
                k = w & -w
                s |= X[k.bit_length() - 1]
                w ^= k
            return s

        return one(a), one(b)

    def close(self, rows):
        tab = {}
        ready = []

        def include(p):
            k, h = pivot(tab, p)
            if k:
                tab[k] = h
                if k <= self.low:
                    ready.append(h)

        for p in rows:
            include(p)
        # New pivots of degree at most two extend this queue.
        for p in ready:
            moved = []
            for w in p:
                parts = [0] * self.r
                while w:
                    k = w & -w
                    parts = [a | b for a, b in zip(parts, self.mul[k.bit_length() - 1])]
                    w ^= k
                moved.append(parts)
            for q in zip(*moved):
                include(q)
        # Project by a second elimination with forgotten terms high.
        assert 1 not in tab
        B = linear(self.move(x, self.change) for x in tab.values())
        assert len(B) == len(tab)
        return [p for k, p in B.items() if k <= len(self.B)]

    def eq(self, f, g=None):
        # Product of two affine forms with the constant in their LAST slot.
        if g is None:
            g = self.c
        A = np.outer(f, g)
        u = [
            A[-1, -1],
            *(A[:-1, -1] + A[-1, :-1]),
            *(A[i, j] + (i != j) * A[j, i] for i, j in cwr(range(self.r), 2)),
        ]
        return tuple(
            int.from_bytes(
                np.packbits(np.array(u) % 3 == d, bitorder="little"), "little"
            )
            for d in [1, 2]
        )

    def option(self, i):
        a, b = self.id[2 * i : 2 * i + 2]
        return np.array([self.c - a - b, a, b])

    def shift(self, P, a):
        return np.roll(P, a, axis=0)

    def step(self, R, k, first=False, pin=False, end=False, back=False):
        eq = [self.move(p, self.dech if back else self.enter) for p in R]
        t, y, b, z, v, prev, a, w = map(self.option, range(8))

        def same(x, q):
            for h in x - q:
                eq.append(self.eq(h))

        def tr(x):
            return x[1] - x[2]

        if first or end:
            same(prev if first else b, y)
            same(b if first else v, t)
            same(a if first else z, y[[0, 2, 1]])
        if pin:
            eq.append(self.eq(z[0] - self.c))
        # The two arriving and two departing raw colours of this cell.
        x = self.shift(a, -k)
        h = self.shift(prev, k + 1)
        V = self.shift(v, 2)
        W = self.shift(w, 1)
        rest = np.stack([self.c] * 3)
        # Eliminate the other three internal edges by their label totals.
        u = rest - z - w
        s = rest - x - W
        q = rest - V - s
        same(h + u + q, rest)
        for P in (t, y, b, z, V, prev, a, w, u, s, q):
            for i, j in combinations(P, 2):
                eq.append(self.eq(i, j))
        for tri in [(z, w, u), (V, s, q), (x, W, s), (h, u, q)]:
            for col in zip(*tri):
                for i, j in combinations(col, 2):
                    eq.append(self.eq(i, j))
        # Conservation gives these linear equations by telescoping.
        eq.append(self.eq(tr(a) + tr(b) + tr(prev) - tr(t)))
        eq.append(self.eq(tr(z) + tr(v) + tr(b) - tr(t)))
        return self.close([self.move(p, self.flip) for p in eq] if back else eq)


def equal(x, y):
    return len(x) == len(y) == len(linear(x + y))


def excludes(space):
    # The first nonconstant column of the second trit, i.e. [Y=1].
    return pivot(linear(space), (1 << 3, 0))[0] == 0


def run(n):
    M = Block()
    L = [[] for i in range(n)]
    R = [[] for i in range(n)]
    m = n // 2

    def step(i, S, back=False):
        return M.step(S, int((i - 1) % n >= m), i == 0, i == m - 1, i == n - 1, back)

    for i in range(n):
        L[i] = step(i, L[i - 1])
    if n == 12:
        assert excludes(L[-1])
        print(n, "forward proves the exclusion", len(L[-1]))
        return L, R
    assert not any(map(excludes, L))
    for i in range(n - 1, 3, -1):
        R[i - 1] = step(i, L[i] + R[i], True)
    assert excludes(R[3])
    print(n, "back through cell 4", len(R[3]))
    if n >= 24:
        for j in (5, m + 2):
            assert j + 3 < n - 1 and m - 1 not in range(j + 1, j + 4)
            assert len({int((i - 1) % n >= m) for i in range(j + 1, j + 4)}) == 1
            for E in (L, R):
                assert E[j] and equal(E[j], E[j + 3])
            print("equal spaces at", j, j + 3, "ranks", len(L[j]), len(R[j]))

    return L, R


def lookup(C, x, y):
    M = RainbowSource(C)
    T = M.triples
    I = np.eye(len(T) + 1, dtype=int)
    N = reduce_affine(
        np.array(
            [
                sum(I[i] for i in R) - I[-1]
                for k in range(3)
                for R in buckets(T, range(len(T)), k).values()
            ]
            + [I[requested_index(M, x)] - I[-1]]
        )
    )
    cap = Closure(N.shape[1] - 1, 2, products(T, N))
    g = N[requested_index(M, y)]
    J = cap.reduced(masks(np.roll(g, 1)))
    assert cap.summary() == (1176, [215, 420], False) and J != (0, 0)
    print("direct quadratic", x, y, cap.summary())


def match(r, seed, C):
    # Independently match every rare signed literal to the ordered presentation.
    _, T, _ = next(charts(r))
    D, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    assert C == D
    M = RainbowSource(C)
    k = [K[3 * i + 1] for i in range(len(T))]
    order = [requested_index(M, key) for key in k]
    assert sorted(order) == list(range(len(T)))

    def scopes(A, labels):
        return Counter(
            tuple(sorted(labels[v] for v in R))
            for j in range(3)
            for R in buckets(A, range(len(A)), j).values()
        )

    assert scopes(T, order) == scopes(M.triples, range(len(T)))
    return k


def evaluate(k, W, n, tables):
    # Check every retained equation on an actual signed lift, using raw options.
    readings = []
    for e in range(2 * n):
        colours = [
            (d - 2 * (e % 2)) % 3
            for d, literal in enumerate(k[3 * e : 3 * e + 3])
            if W[abs(literal)] == (literal > 0)
        ]
        (value,) = colours
        readings.append(value)
    a, b = readings[::2], readings[1::2]
    assert a[0] + b[0] in (0, 3)
    for i in range(n):
        link = (b[-1], b[-2], b[i - 1], a[i], b[i])
        active = {2 * j + d - 1 for j, d in enumerate(link) if d}
        point = sum(1 << j for j, m in enumerate(cut(10)) if active.issuperset(m))
        for rows in tables:
            for x, y in rows[i]:
                assert ((x & point).bit_count() - (y & point).bit_count()) % 3 == 0


def signed(r, seed, tables):
    C, (a, b) = pins(*separated(r)[:-1], seed)
    if tables:
        k = match(r, seed, C)
    if r == 2:
        lookup(C, a[0], b[1])
    # Independently score both live siblings and the same Y after relaxing X.
    for i, j in ((0, 0), (0, 2), (1, 1)):
        W = both(C, (a[i], b[j]), [], try_plane=True)
        assert W and score(C, W) == 0
        assert (W[abs(b[1])] == (b[1] > 0)) == (j == 1)
        if tables and i == 0:
            evaluate(k, W, 6 * r, tables)
        V = W | {len(W) + k: 0 for k in range(1, 5)}
        assert [score(force(force(C, a[i]), u), V) for u in b] == [
            int(k != j) for k in range(3)
        ]
    print("signed", len(C), a[0], b)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    tables = {n: run(n) for n in (12, 18, 24, 30)}
    for r in (2, 3, 4, 5, 25):
        for seed in (37, 38):
            signed(r, seed, tables.get(6 * r))
