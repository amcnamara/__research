"""Optimal binary covers on the actual signed 3-SAT permission catalogue.

Each test uses the complete list of physical inputs. A mask on two
genuine negatives records which support an entire proof of one name.
No sharing assumption is needed for the mask test in these trees.
"""

from collections import Counter
from itertools import pairwise, product
from math import comb, log2

from reading_a_sat_word_from_a_short_negative_support import Gates
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public


class Catalogue:
    def __init__(self, k, b):
        self.k, self.b = k, b
        self.v = (k + 4) * b + 6
        self.n = 8 * comb(self.v, 3)
        self.chain = []
        self.extras = []
        self.local = set()
        for i in range(b):
            start = i * (k + 4) + 1
            *x, a, u, c, w, z = range(start, start + k + 4)
            rows = [(x[0],)] + [(-p, t) for p, t in pairwise(x)] + [(-x[-1],)]
            assert len(rows) == k

            def encode(pads, rows=rows):
                return [
                    [
                        public(self.v, R + tuple(s * p for s, p in zip(sign, pads)))
                        for sign in product((-1, 1), repeat=3 - len(R))
                    ]
                    for R in rows
                ]

            A = encode((a, u))
            B = encode((c, w))
            E = [public(self.v, (xj, a, z)) for xj in x] + [public(self.v, (a, u, z))]
            self.chain.append((A, B))
            self.extras.append(E)
            self.local.update(j for chain in [A, B] for group in chain for j in group)
            self.local.update(E)
        assert len(self.local) == (5 * k + 8) * b
        self.others = set(range(self.n)) - self.local
        self.reserves = []
        for p in [self.v - 5, self.v - 2]:
            T = {
                public(self.v, tuple(s * t for s, t in zip(sign, range(p, p + 3))))
                for sign in product((-1, 1), repeat=3)
            }
            assert len(T) == 8 and T <= self.others
            self.reserves.append(T)
        assert not self.reserves[0] & self.reserves[1]

    def circuit(self, first):
        D = Gates(self.n)
        top = []
        for (A, B), E in zip(self.chain, self.extras, strict=True):
            R, S = (D.any(D.X[j] for row in C for j in row) for C in [A, B])
            L = D.all(D.X[j] for j in E)
            neg = D.any(D.X[j] ^ 1 for j in E)
            if first:
                t = D.either(D.both(neg, R), D.both(L, S))
            else:
                t = D.both(D.either(L, R), D.either(neg, S))
            top.append(t)
        top.append(D.any(D.X[j] for j in sorted(self.others)))
        g = D.all(top)
        reached = D.reachable(g)
        assert all(reached[2 + 2 * j] for j in range(self.n))
        assert {j for j in range(self.n) if reached[3 + 2 * j]} == {
            j for E in self.extras for j in E
        }
        count = self.n + self.k * self.b - 1
        assert len(D.left) == count == sum(reached[D.offset :])
        return D, g

    def word(self, s):
        Y = set()
        for i, ((A, B), E) in enumerate(zip(self.chain, self.extras, strict=True)):
            for j in range(self.k):
                if (s >> (i * self.k + j)) & 1:
                    Y.add(E[j])
                else:
                    Y.update(A[j] + B[j])
        return Y

    def read(self, Y):
        return [int(j not in Y) for j in range(self.n)]

    def essential(self, layouts):
        # Contexts where raising the indexed permission strictly raises
        # or strictly lowers the output. Other blocks and W are positive.
        trials = []
        for (A, B), E in zip(self.chain, self.extras, strict=True):
            R, S = ({j for row in C for j in row} for C in [A, B])
            for s in R:
                trials.append((R | {E[0]}, s, 1))
            for s in S:
                trials.append((S, s, 1))
            for s in E:
                trials.append((R | {s}, s, 1))
                trials.append((S | {s}, s, -1))
        for Y, j, change in trials:
            assert j in Y
            for D, g in layouts:
                values = D.evaluate([self.read(Y), self.read(Y - {j})])[g]
                assert values == (2 if change == 1 else 1)
        # Every off-layout literal can be the only one left in W.
        for D, g in layouts:
            # Split into small batches to avoid materializing a square.
            rem = sorted(self.others)
            assert D.evaluate([self.read(self.others)])[g] == 0
            for t in range(0, len(rem), 128):
                group = rem[t : t + 128]
                alpha = [0] * self.n
                for j in self.local:
                    alpha[j] = (1 << len(group)) - 1
                for i, j in enumerate(group):
                    alpha[j] = 1 << i
                assert table(D, alpha, len(group))[g] == (1 << len(group)) - 1


def table(D, inputs, size):
    U = (1 << size) - 1
    Z = [0, U]
    for value in inputs:
        Z.extend([value, value ^ U])
    for a, b in zip(D.left, D.right, strict=True):
        value = Z[a] & Z[b]
        Z.extend([value, value ^ U])
    return Z


def masks(D, g, rows):
    Z = D.evaluate(rows)
    # Bit 0 on the original word. Bits 1,2 on its negative neighbours.
    cache = {}
    for j, mark in enumerate(D.reachable(g)):
        if not mark or not Z[j] & 1:
            continue
        hit = Z[j] >> 1
        if j < D.offset:
            cache[j] = {hit}
            continue
        idx, op = divmod(j - D.offset, 2)
        a, b = D.left[idx] ^ op, D.right[idx] ^ op
        if op:
            children = cache.get(a, set()) | cache.get(b, set())
        else:
            children = {s & t for s, t in product(cache[a], cache[b])}
        cache[j] = {m & hit for m in children}
        assert cache[j] and 0 not in cache[j]
    return cache.get(g, set())


def affine(dim):
    N = 1 << dim
    vec = {frozenset([0])}
    todo = list(vec)
    while todo:
        H = todo.pop()
        for i in range(N):
            T = H | {j ^ i for j in H}
            if T not in vec:
                vec.add(T)
                todo.append(T)
    return {sum(1 << (i ^ j) for i in H) for H in vec for j in range(N)}


def reduced(layout, rows):
    D, g = layout
    N = len(rows)
    U = (1 << N) - 1
    # Local to a fixed H. All true names on these words have already
    # had an actual supporting proof checked by masks.
    F = D.evaluate(rows)
    return lambda I: trial(D, g, U, F, I)


def trial(D, g, U, F, H):
    values = [0] * len(F)
    for j, mark in enumerate(D.reachable(g)):
        if not mark:
            continue
        if H is not None and F[j] & H == H:
            values[j] = U
        elif j < D.offset:
            values[j] = 0 if j % 2 else F[j]
        else:
            idx, op = divmod(j - D.offset, 2)
            a, b = values[D.left[idx] ^ op], values[D.right[idx] ^ op]
            values[j] = (a | b) if op else (a & b)
    return values[g]


def check(k, b, scan):
    P = Catalogue(k, b)
    A = Permissions(P.v)
    layouts = [P.circuit(t) for t in [True, False]]
    P.essential(layouts)
    pos = 0
    rows = []
    N = 1 << (k * b)
    for s in range(N):
        expected = all((s >> (k * i)) % (1 << k) for i in range(b))
        Y = P.word(s)
        A.check(Y, expected)
        test = [P.read(Y)]
        rows.append(test[0])
        for T in P.reserves:
            A.check(Y | T, False)
            test.append(P.read(Y | T))
        for D, g in layouts:
            assert masks(D, g, test) == ({1, 2, 3} if expected else set())
        if expected:
            pos |= 1 << s
    assert pos.bit_count() == ((1 << k) - 1) ** b
    print(
        "K B v n gates positives",
        k,
        b,
        P.v,
        P.n,
        len(layouts[0][0].left),
        pos.bit_count(),
    )
    # Test the monotone part alone, without declaring any name held.
    lookup, free = [reduced(p, rows) for p in layouts]
    assert lookup(None) == 0 and free(None) == pos
    opt = (1 << (k - 1)) ** b
    if scan:
        hist = Counter()
        for H in affine(k * b):
            assert free(H) & H == H & pos
            accepted = lookup(H) & H
            assert accepted == (H if H & pos == H else 0)
            hist[accepted.bit_count()] += 1
        assert sum(hist.values()) == 307 and max(hist) == opt
        print("affine subsets, surviving counts", dict(sorted(hist.items())))
    incidences = Counter()
    for forms in product(range(1, 1 << k), repeat=b):
        H = sum(
            1 << s
            for s in range(N)
            if all((a & (s >> (i * k))).bit_count() % 2 for i, a in enumerate(forms))
        )
        assert H.bit_count() == opt and lookup(H) & H == H
        for j in range(N):
            if H >> j & 1:
                incidences[j] += 1
    assert set(incidences.values()) == {opt} and len(incidences) == pos.bit_count()
    print("successful affine volume, selector bits", opt, log2(len(incidences) / opt))


if __name__ == "__main__":
    check(2, 2, True)
    check(3, 2, False)
