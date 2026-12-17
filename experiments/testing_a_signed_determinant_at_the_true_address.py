"""Determinants at a retained old parity bit on a signed power layout.

Independent occurrence signs first give an exact Walsh coefficient.
Check its size after clipping and with a connected string of pins.
"""

import gc
from collections import Counter
from fractions import Fraction as F
from functools import partial, reduce
from itertools import product
from operator import xor
from random import Random

from pairing_hidden_affine_factors_at_a_genuine_power_reading import (
    PAD,
    SIZE,
    bit,
    circuit,
    make_source,
    packed,
    parity,
    quotient,
    read,
    relabel,
    rename,
    satisfied,
    ternary,
)


def force(names, word):
    return [
        tuple(a * s for a, s in zip(names, signs))
        for signs in product((-1, 1), repeat=3)
        if any(bit(word, a * s) for a, s in zip(names, signs))
    ]


def tours(H):
    hits = {}
    for i, a in enumerate(t for row in H for t in row):
        hits.setdefault(abs(a), []).append(i)
    return hits


def rows(H):
    n = 3 * len(H)
    direct, alt = [], [None] * n
    pred = {
        v: u for tree in tours(H).values() for u, v in zip(tree, tree[1:] + tree[:1])
    }
    for i, a in enumerate(t for row in H for t in row):
        spoke = [0] * n
        spoke[i] = 1
        rim = spoke[:]
        rim[3 * (i // 3) + (i + 1) % 3] = -1
        direct.append(rim if a > 0 else spoke)
        alt[pred[i]] = spoke if a > 0 else rim
    return list(zip(direct, alt))


def det(A):
    A = [r[:] for r in A]
    sign, prev = 1, 1
    for j in range(len(A) - 1):
        i = next((i for i in range(j, len(A)) if A[i][j]), None)
        if i is None:
            return 0
        if i != j:
            A[i], A[j] = A[j], A[i]
            sign = -sign
        p = A[j][j]
        for i in range(j + 1, len(A)):
            b = A[i][j]
            for k in range(j + 1, len(A)):
                x = p * A[i][k] - b * A[j][k]
                assert x % prev == 0
                A[i][k] = x // prev
        prev = p
    return sign * A[-1][-1]


def evaluate(M, r):
    return det(
        [
            [x + (-1 if (r >> i) & 1 else 1) * y for x, y in zip(a, b)]
            for i, (a, b) in enumerate(M)
        ]
    )


def coeff(M):
    # Keep independent sets of incidence rows. A tree is nonsingular
    # over either the binary field or the reals. Retain its actual sign.
    bits = [
        [sum((x != 0) << j for j, x in enumerate(row)) for row in pair] for pair in M
    ]

    def walk(i, mask, basis, A):
        if i == len(M):
            d = det(A)
            assert abs(d) == 1
            yield mask, d
            return
        for j, x in enumerate(bits[i]):
            while x:
                k = x.bit_length() - 1
                if k not in basis:
                    yield from walk(
                        i + 1, mask | (j << i), basis | {k: x}, A + [M[i][j]]
                    )
                    break
                x ^= basis[k]

    return dict(walk(0, 0, {}, []))


def transform(a):
    w = 1
    while w < len(a):
        for start in range(0, len(a), 2 * w):
            for j in range(start, start + w):
                x, y = a[j], a[j + w]
                a[j], a[j + w] = x + y, x - y
        w *= 2


def encode(H, X):
    return sum(bit(X, abs(a)) << j for j, a in enumerate(a for row in H for a in row))


def exact():
    H = force((1, 2, 3), 1)
    assert [x for x in range(8) if all(any(bit(x, t) for t in c) for c in H)] == [1]
    M = rows(H)
    spectrum = coeff(M)
    X = encode(H, 1)
    assert len(spectrum) == 916 and spectrum[X] == 1
    a = [0] * (1 << len(M))
    for i, d in spectrum.items():
        a[i] = d
    transform(a)
    for i in (0, 3, 515, 683139):
        assert a[i] == evaluate(M, i)
    hist = Counter((d, 1 - 2 * parity(X & i)) for i, d in enumerate(a))
    assert max(map(abs, a)) == 510
    assert sum(d * t * c for (d, t), c in hist.items()) == len(a)
    assert sum(d * d * c for (d, t), c in hist.items()) == 916 * len(a)
    zero = F(sum(c for (d, t), c in hist.items() if d == 0), len(a))
    clip = F(sum(((d > 0) - (d < 0)) * t * c for (d, t), c in hist.items()), len(a))
    best = F(sum(abs(hist[d, 1] - hist[d, -1]) for d in set(a)), len(a))
    assert (zero, clip, best) == (F(2413, 8192), F(217, 8192), F(433, 8192))
    print(
        len(a),
        "Walsh inputs, square mean",
        len(spectrum),
        "zero/clip/best",
        zero,
        clip,
        best,
        flush=True,
    )


def family(n):
    H = []
    for i in range(n):
        a, b, c = (1, 2, 4) if i == 0 else (3 * i + 2, 3 * i + 3, 3 * i + 4)
        z = 3 if i == 0 else 3 * i + 1
        H.extend([(a, z, b), (-a, z, -b)])
        H.extend(force((b, z, c), 0))
    return H


def mask(H, r):
    return reduce(
        xor,
        (
            1 << (abs(a) - 1)
            for i, a in enumerate(t for row in H for t in row)
            if r >> i & 1
        ),
        0,
    )


def tests():
    H = family(1)
    assert [x for x in range(16) if all(any(bit(x, t) for t in c) for c in H)] == [1]
    M = rows(H)
    for r in range(8):
        fix = (r & 1) | ((r & 2) << 2) | (r & 4)
        for s in (1, -1):
            vector = [s if j == 3 else int(j == 0) for j in range(27)]
            good = all(
                sum(
                    (u + (-1 if fix >> i & 1 else 1) * v) * w
                    for u, v, w in zip(a, b, vector)
                )
                == 0
                for i, (a, b) in enumerate(M)
            )
            assert good == (r == (0 if s == -1 else 7))
    rng = Random(37)
    found = {}
    for _ in range(1000):
        r = rng.getrandbits(27)
        if mask(H, r) != 2:
            continue
        d = evaluate(M, r)
        if d or (r & 13) in (0, 13):
            found.setdefault((d > 0) - (d < 0), (r, d))
        if len(found) == 3:
            break
    assert tuple(found[i][0] for i in (-1, 0, 1)) == DRAWS
    print("same mask", found, flush=True)
    for k in (2, 5):
        G = family(k)
        T = rows(G)
        word = 1 + sum(1 << (3 * i + 1) for i in range(1, k))
        t = encode(G, word)
        assert all(any(bit(word, a) for a in c) for c in G)
        assert abs(det([p[t >> i & 1] for i, p in enumerate(T)])) == 1
        for h in range(k):
            # Keep all unrelated occurrence signs arbitrary.
            start = 27 * h
            for y in (0, 1):
                test = (rng.getrandbits(27 * k) & ~(13 << start)) | ((13 * y) << start)
                v = [
                    int(i == start) + (2 * y - 1) * int(i == start + 3)
                    for i in range(27 * k)
                ]
                assert all(
                    sum(
                        (a + (-1 if test >> i & 1 else 1) * b) * c
                        for a, b, c in zip(r, s, v)
                    )
                    == 0
                    for i, (r, s) in enumerate(T)
                )


DRAWS = (4570998, 55963805, 88017499)


def source(old, *, flip=0):
    rng = Random(504)
    base = reduce(xor, (rng.randrange(32) for _ in range(5)))
    C, truth, val, m = make_source(old=old, first_row_delta=base ^ 4 ^ flip)
    for i in range(36, 40):
        for row in ternary((i if bit(truth, i) else -i,), PAD):
            C.remove(row)
    H = family(1)[:2] + force((2, 3, 4), old)
    C.extend(tuple(a + 35 if a > 0 else a - 35 for a in row) for row in H)
    assert all(
        len(set(map(abs, row))) == 3 and any(bit(truth, a) for a in row) for row in C
    )
    assert bit(truth, 74) == (parity(old & 2) ^ flip)
    return C, truth, val, m


def recover(cols, clauses):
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
            order = (1, 3, 2) if 1 in values else (2, 3, 4)
            H.append(tuple(values[i] for i in order))
    H.sort(key=lambda row: (-3, -row[0], 0) if abs(row[0]) == 1 else row)
    assert len(H) == 9 and H[:2] == family(1)[:2]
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
    assert q == 4
    M = rows(H)
    assert all(mask(H, r) == q >> 1 for r in DRAWS)
    return [evaluate(M, r) for r in DRAWS]


def cut(a, b, loops, images, site, d):
    vals = [packed(t, loops) for t in (a, b)]
    assert vals[0] ^ vals[1] in images and bit(a, site) == bit(b, site)
    win = 0
    for target, B, i in product(images, range(256), range(8)):
        flag = parity(target & B)
        out = []
        for t, v in zip((a, b), vals):
            use = (1 ^ bit(t, site) ^ (d < 0) ^ flag) if d else 0
            out.append(parity(v & B) ^ (((v >> i) & 1) & use))
        win += out[0] ^ out[1]
    return F(win, len(images) * 256 * 8)


def signed(old):
    case = partial(source, old)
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
    D = recover(cols, clauses)
    assert D == ([-8, 0, 16] if old == 1 else [16, 0, -44])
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
        assert fake == F(1, 2)
        gains.append(real - fake)
    assert gains == [F(-1, 32), 0, F(1, 32)]
    print(
        "signed",
        old,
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
    exact()
    tests()
    for old in (1, 2):
        # Avoid repeated long cyclic-GC traversals of the materialized print.
        gc.disable()
        try:
            signed(old)
        finally:
            gc.enable()
            gc.collect()
