"""Read parity directions on the reduced signed power layouts.

Compute inverse pairings in the binary extension with polynomial 0x11d.
The sampled ranks in these fixed cases are separately verified over all
coefficient rows in checking_the_measured_pfaffian_tangent_spaces.
"""

import gc
from fractions import Fraction
from functools import cache, partial, reduce
from operator import xor
from random import Random

from choosing_the_last_occurrence_rows_after_a_partial_sign_split import signed
from pricing_an_extra_label_on_a_measured_pfaffian import cycle
from testing_a_signed_determinant_at_the_true_address import (
    PAD,
    SIZE,
    bit,
    circuit,
    cut,
    make_source,
    packed,
    parity,
    quotient,
    read,
    relabel,
    rename,
    rows,
    satisfied,
    ternary,
    tours,
)

# Zero-based occurrence indices. The first three-name tree contains the
# entire first name, so perturbing it must also differentiate a tree row.
TREE = (0, 1, 2, 3, 6, 9, 12, 15, 18)
H4 = (
    (-1, -2, -3),
    (-1, 2, -3),
    (-1, 3, -4),
    (1, -2, -3),
    (1, 2, -3),
    (1, 3, -4),
    (1, 3, 4),
    (2, 3, 4),
)
TREE4 = (20, 3, 5, 18, 6, 21, 14, 17, 22, 11, 1)
CYCLE4 = (
    15,
    21,
    7,
    9,
    1,
    2,
    3,
    22,
    23,
    12,
    13,
    5,
    0,
    4,
    11,
    18,
    14,
    8,
    6,
    16,
    17,
    10,
    19,
    20,
)


def gfprod(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a = (a << 1) ^ (0x11D if a & 128 else 0)
    return r


LUT = [bytes(gfprod(a, b) for b in range(256)) for a in range(256)]
INV = [row.index(1) if a else 0 for a, row in enumerate(LUT)]


def inverse(A):
    n = len(A)
    B = []
    for j, row in enumerate(A):
        B.append((1 << (8 * (n + j))) ^ int.from_bytes(row, "little"))
    m = n * 2
    for i in range(n):
        h = i * 8
        j = next((j for j in range(i, n) if B[j] >> h & 255), None)
        if j is None:
            return
        B[i], B[j] = B[j], B[i]
        P = B[i].to_bytes(m, "little").translate(LUT[INV[B[i] >> h & 255]])
        B[i] = int.from_bytes(P, "little")
        for j in range(n):
            if i != j:
                s = B[j] >> h & 255
                if s:
                    B[j] ^= int.from_bytes(P.translate(LUT[s]), "little")
    return [row >> (8 * n) for row in B]


def basis(A, x):
    while x:
        h = x.bit_length() - 1
        if h not in A:
            A[h] = x
            return True
        x ^= A[h]
    return False


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def ingredients(H, successors):
    pairs = rows(H)
    n = len(pairs)
    names = tours(H)
    Y = [None] * n
    for positions in names.values():
        assert {successors[i] for i in positions} == set(positions)
        j = positions[0]
        for t in range(len(positions)):
            j = successors[j]
            assert (j == positions[0]) == (t == len(positions) - 1)
        for h, i in zip(positions[-1:] + positions[:-1], positions):
            a, c = (
                sum((b % 2) << k for k, b in enumerate(row))
                for row in (pairs[i][0], pairs[h][1])
            )
            b, d = (1 << (n + i), 1 << (n + successors[i]))
            Y[i] = (a, b, c, d)
    return Y, [v[0] for _, v in sorted(names.items())]


class Layout:
    def __init__(self, H, S, C):
        Y, marks = ingredients(H, C)
        # Check the announced forest directly.
        component = {}
        for i in S:
            a, b = abs(H[i // 3][i % 3]), -1 - i // 3
            x, y = component.get(a, {a}), component.get(b, {b})
            assert x.isdisjoint(y)
            both = x | y
            for h in both:
                component[h] = both
        self.S = S
        self.marks = marks
        self.N = len(Y)
        self.rem = [i for i in range(len(Y)) if i not in S]
        self.n = len(self.rem)
        self.P = Y

        self.M = 2 * len(Y) + 2 * len(S)
        self.border = [bytearray(self.M) for _ in range(self.M)]
        B = {}
        for j, i in enumerate(S):
            a, b, c, d = Y[i]
            for t, x in enumerate([a ^ d, b ^ c]):
                assert basis(B, x)
                for u in bits(x):
                    h = 2 * (len(Y) + j) + t
                    self.border[h][u] = self.border[u][h] = 1
        self.ambient = [h for h in range(2 * len(Y)) if h not in B]
        self.col = [list(bits(t)) for i in self.rem for t in Y[i]]
        self.entries = []
        for a, b, c, d in (Y[i] for i in self.rem):
            self.entries.append(
                [(r, s) for x, y in [(a, b), (c, d)] for r in bits(x) for s in bits(y)]
            )


def gramdata(T, z):
    A = [row[:] for row in T.border]
    for q, E in zip(z, T.entries):
        for r, s in E:
            A[r][s] ^= q
            A[s][r] ^= q
    B = inverse(A)
    if B is None:
        return

    def dot(V, x):
        t = 0
        for j in V:
            t ^= x[j]
        return t

    U = [dot(indices, B).to_bytes(T.M, "little") for indices in T.col]
    G = [bytes(dot(V, row) for V in T.col) for row in U]
    W = [bytes(row[j] for j in T.ambient) for row in U]
    Y = [1]
    for i in T.marks:
        if i in T.S:
            h = 2 * (T.N + T.S.index(i))
            Y.append(dot(bits(T.P[i][-1]), B).to_bytes(T.M, "little")[h])
        else:
            j = T.rem.index(i)
            Y.append(LUT[z[j]][G[4 * j + 2][4 * j + 3]])
    return bytes(Y), G, W


def masks(m):
    w = 1
    while w < m:
        yield (
            7 * w,
            int.from_bytes(
                ((1 << (2 * w)) - 1).to_bytes(2 * w, "little") * (m // (w * 2)),
                "little",
            ),
        )
        w *= 2


@cache
def packparams(n):
    m = 1 << (n - 1).bit_length()
    return int.from_bytes(bytes([1]) * m, "little"), list(masks(m))


def compress(row):
    n = len(row)
    x = int.from_bytes(row, "little")
    ones, params = packparams(n)
    for b in range(8):
        a = (x >> b) & ones
        for h, mask in params:
            a = (a | (a >> h)) & mask
        yield a


def build(T, z, split=False):
    # Divide by Pf(A). W pairs the four local rows with the chosen
    # ambient coordinates. G pairs the local rows with one another.
    DATA = gramdata(T, z)
    if not DATA:
        return
    Y, G, W = DATA
    d = len(W[0])
    q = len(W)
    row = bytearray(Y)

    def value(r):
        return int.from_bytes(r, "little")

    def mult(j, a):
        return value(W[j].translate(LUT[a]))

    for i, x in enumerate(z):
        a, b, c, e = range(4 * i, 4 * i + 4)
        off = LUT[x]
        h = off[G[a][b] ^ G[c][e]]
        for r in range(q):
            s = z[r // 4]
            m = LUT[off[s]]
            p = mult(r, LUT[s][h ^ (i != r // 4)])
            p ^= (
                mult(a, m[G[r][b]])
                ^ mult(b, m[G[r][a]])
                ^ mult(c, m[G[r][e]])
                ^ mult(e, m[G[r][c]])
            )
            row.extend(p.to_bytes(d, "little"))
        if split:
            # Extra degree-two projection, zero for i=s here. That
            # column is already present in the first test when i=s.
            vol = LUT[G[a][b]][G[c][e]] ^ LUT[G[a][c]][G[b][e]] ^ LUT[G[a][e]][G[b][c]]
            J = [a, b, c, e]
            for r in range(q):
                if r // 4 == i:
                    row.extend(bytes(d))
                    continue
                s = off[off[z[r // 4]]]
                p = mult(r, LUT[s][vol])
                for h in J:
                    v = 0
                    for t in J:
                        if t != h:
                            f, g = [v for v in J if v not in (t, h)]
                            v ^= LUT[G[t][r]][G[f][g]]
                    p ^= mult(h, LUT[s][v])
                row.extend(p.to_bytes(d, "little"))
    return bytes(row)


def sample(T, split=False, seed=63, budget=1488):
    B = {}
    rng = Random(seed)
    q = len(T.marks) + 1
    rank = 0
    for it in range(budget):
        z = [rng.randrange(1, 256) for _ in range(T.n)]
        row = build(T, z, split)
        if not row:
            continue
        for x in compress(row):
            basis(B, x)
        if it % 12 == 11:
            if len(B) == rank:
                break
            rank = len(B)
    print(
        "sample",
        it + 1,
        "rank",
        len(B),
        "projected",
        sorted(B[k] for k in B if k < q),
        flush=True,
    )
    return B


def answer(B, n, mask):
    # Seek c in {0,1} with cG + H_mask in the space of corrections.
    candidates = [
        c
        for c in (0, 1)
        if all(not parity(r & ((mask << 1) | c)) for k, r in B.items() if k <= n)
    ]
    return (-1) ** candidates[0] if len(candidates) == 1 else 0


def predict(H, q):
    T = Layout(H, TREE, cycle)
    B = sample(T)
    return answer(B, len(T.marks), q)


def natural(H):
    P = tours(H)
    C = [None] * (len(H) * 3)
    for positions in P.values():
        for i, j in zip(positions, positions[1:] + positions[:1]):
            C[i] = j
    S = []
    component = {}
    for i in range(len(C)):
        a, b = abs(H[i // 3][i % 3]), -1 - i // 3
        x, y = component.get(a, {a}), component.get(b, {b})
        if x.isdisjoint(y):
            S.append(i)
            for k in x | y:
                component[k] = x | y
    return S, C


@cache
def four_data(H):
    T = Layout(H, TREE4, CYCLE4)
    B = sample(T)
    F = sample(T, True)
    U = sample(Layout(H, *natural(H)))
    return [B, F, U]


def source4(mask, *, flip=0):
    rng = Random(504)
    base = reduce(xor, (rng.randrange(32) for _ in range(5)))
    C, truth, val, m = make_source(old=3, first_row_delta=base ^ (mask << 1) ^ flip)
    for i in range(36, 40):
        for row in ternary((i if bit(truth, i) else -i,), PAD):
            C.remove(row)
    C.extend(tuple(a + 35 if a > 0 else a - 35 for a in row) for row in H4)
    assert all(
        len(set(map(abs, row))) == 3 and any(bit(truth, a) for a in row) for row in C
    )
    assert bit(truth, 74) == (parity(3 & mask) ^ flip)
    return C, truth, val, m


def recover4(cols, clauses, extra=None):
    # The finite control makes the chosen layout dictionary public.
    sites = (1, 2, *range(36, 70))
    back = {abs(cols[i]): (i if cols[i] > 0 else -i) for i in sites}
    C = set()
    for a, b, c in clauses:
        if abs(a) in back and abs(b) in back and abs(c) in back:
            C.add(frozenset(back[t] if t > 0 else -back[-t] for t in (a, b, c)))
    H = []
    for row in C:
        if all(36 <= abs(t) < 40 for t in row):
            values = {abs(t) - 35: t - 35 if t > 0 else t + 35 for t in row}
            H.append(tuple(values[i] for i in sorted(values)))
    H = tuple(sorted(H))
    q = 0
    for root in range(45, 70, 5):
        hit = [
            v
            for v in (1, -1)
            if all(frozenset(c) in C for c in ternary((root * v,), PAD))
        ]
        assert len(hit) == 1
        q ^= int(hit[0] == 1)
        for j in range(4):
            x = root + j
            if frozenset((x, 36 + j, -(x + 1))) in C:
                q ^= 2 << j
            else:
                assert all(frozenset(c) in C for c in ternary((x, -(x + 1)), PAD))
    assert q % 2 == 0 and len(H) == 8
    bonus = [] if extra is None else [extra(H, q >> 1)]
    return [answer(B, 4, q >> 1) for B in four_data(H)] + bonus


def signed4(mask, extra=None):
    case = partial(source4, mask)
    printer, actual = circuit(400, source=case)
    n, C = printer.full()
    cols, clauses = rename(n, C, Random(847))
    del C
    model = read(n, clauses, power=4)
    cells, images = quotient(model, 256)
    assert n == SIZE and not model.unsafe and len(images) == 8
    assert tuple(g.bit_length() for g in cells) == model.loops
    assert all(g.bit_count() == 1 for g in cells)
    assert all(g.bit_count() == 4 for g in images)
    D = recover4(cols, clauses, extra)
    assert D == [0] + [(-1) ** parity(mask & 3)] * (2 + (extra is not None))
    site = cols[74]
    a, b = (relabel(w, cols) for w in printer.pair(actual))
    assert satisfied(clauses, a, b)
    _, other, _, _ = case(flip=1)
    u, v = (relabel(w, cols) for w in printer.pair(other))
    assert packed(a ^ b, model.loops) != packed(u ^ v, model.loops)
    gains = []
    for d in D:
        real = cut(a, b, model.loops, images, site, d)
        fake = (real + cut(u, v, model.loops, images, site, d)) / 2
        assert fake == Fraction(1, 2)
        gains.append(real - fake)
    assert gains == [0] + [Fraction(1, 32)] * (2 + (extra is not None))
    print(
        "signed 4",
        mask,
        n,
        len(clauses),
        site,
        D,
        "matched",
        fake,
        "gains",
        gains,
        flush=True,
    )


if __name__ == "__main__":
    for a in (8, 9, 1, 2):
        gc.disable()
        try:
            if a >= 8:
                signed4(a)
            else:
                signed(a, extra=predict)
        finally:
            gc.enable()
            gc.collect()
