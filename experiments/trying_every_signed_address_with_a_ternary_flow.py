"""A false branch on the same reduced signed layout. The remaining
unary readings after trial substitution belong to a single vertex star
each. Check all signed equations symbolically and score the actual pair.
"""

import gc
from fractions import Fraction
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from checking_the_old_clauses_under_every_proposed_power_address import (
    PAIRS,
    check,
    fold,
    symbolic,
)
from lifting_a_hidden_flat_in_the_address_sign_test import support
from pricing_a_genuine_address_by_public_quadratic_derivatives import (
    early,
    late,
    source,
)
from testing_a_signed_determinant_at_the_true_address import cut

# Enough vertices to leave room for 3-star pinning and another 3-star degree.
N = 13
H = 3
PAD = 22000
OFFSET = 8 + early.B


def hard():
    # Physical bits encode one-hot trits. Complement the zero slot so
    # the unique all-zero flow has all its old bits set to zero.
    h = []
    outputs = []

    def trit():
        i = 1 + 3 * len(outputs)
        r = (-i, i + 1, i + 2)
        h.append(r)
        h.extend((-a, -b) for a, b in combinations(r, 2))
        outputs.append(r)
        return r

    edges = {p: trit() for p in combinations(range(N), 2)}
    gaps = []
    for i in range(N):
        xs = []
        for (a, b), t in edges.items():
            if a == i:
                xs.append(t)
            if b == i:
                xs.append((t[0], t[2], t[1]))
        x, *rest = xs
        for y in rest:
            z = trit()
            for a, b in product(range(3), repeat=2):
                h.append((-x[a], -y[b], z[(a + b) % 3]))
            x = z
        gaps.append(x[1 if i == 0 else 0])
    # Every local table is the required deterministic trit gate.
    for a, b in product(range(3), repeat=2):
        actual = []
        for c in range(3):
            if all(
                a != i or b != j or c == (i + j) % 3
                for i, j in product(range(3), repeat=2)
            ):
                actual.append(c)
        assert actual == [(a + b) % 3]
    assert sum(v > 0 for v in gaps) == 1
    return h, gaps, 3 * len(outputs)


def build():
    clauses, pins, m = hard()
    # Mode 1 activates the star charges and unclamps the fillers.
    # One paired hard coordinate in every 32, with the remaining
    # hard-column coefficients fixed to zero in this finite control.
    slots = [None] + [i + 1 + (i - 1) // 32 for i in range(1, m + 1)]
    start = slots[-1] + 1
    n = start + 25 * (H + 1) + 2

    def translate(v):
        return slots[abs(v)] * (1 if v > 0 else -1)

    def pad(c):
        return tuple(c) + tuple(range(n - 2, n + 1))[: 3 - len(c)]

    old = [pad([translate(v) for v in row]) for row in clauses]
    old.extend(pad([-1, translate(v)]) for v in pins)
    old.extend(pad([1, -i]) for i in range(2, n - 2))
    old.extend(
        tuple(s * j for s, j in zip(t, range(n - 2, n + 1)))
        for t in product((-1, 1), repeat=3)
        if min(t) < 0
    )
    assert all(len(set(map(abs, c))) == 3 and min(c) < 0 for c in old)
    rng = Random(188201)
    cols = [rng.getrandbits(25) for _ in range(n + 1)]
    for i, x in enumerate(slots[1:], 1):
        if i % 32:
            cols[x] = 0
        else:
            cols[x + 1] = cols[x]
    for j in range(25):
        for i in range(H + 1):
            cols[start + (H + 1) * j + i] = 1 << j
    masks = [
        [
            sum(((c >> (5 * i + j)) & 1) << l for l, c in enumerate(cols))
            for j in range(5)
        ]
        for i in range(5)
    ]
    return cols, masks, old, clauses + [(v,) for v in pins], slots, start, n


def substitute(cols, masks, slots, start, n, true, choice):
    vals = [0] + [3 * ((true >> j) & 1) for j in range(PAD)]
    names = [0] * (PAD + 1)
    for i, x in enumerate(slots[1:]):
        names[OFFSET + x] = 1 << i
        if cols[x]:
            names[OFFSET + x + 1] = 1 << i
    t = OFFSET + n + 5
    for i in range(25):
        t += 1
        for j, x in enumerate(cols[1:], 1):
            t += 1
            names[t] = names[t - 1] ^ (names[OFFSET + j] if x >> i & 1 else 0)
        assert not names[t]
        if i % 5 == 4:
            t += 5
    for z in range(32):
        raw = sum(1 << (5 * j + choice) for j in support(z))
        w = 1 | sum(
            1 << (start + (H + 1) * j + choice % 4 - 1)
            for j in support(raw ^ cols[0] ^ cols[1])
        )
        _, value, query, _ = source(n, w, [], [], masks, PAD)
        assert query == fold(raw) == z
        for j in support(value):
            vals[j + 1] |= PAIRS[z]
    return vals, names


def score(weights, actual, perm, loops, images):
    reverse = {abs(x): (i, x < 0) for i, x in enumerate(perm[1:], 1)}
    # On this fixed layout an ordinary signed site. Keep the sign.
    site = perm[early.TAPS[0]]

    def lookup(x, r):
        i, flip = reverse[abs(x)]
        return ((weights[i] >> r) & 1) ^ flip ^ (x < 0)

    assert len(loops) == 8 and all(t > 0 for t in loops)

    def packed(r):
        return sum(lookup(x, r) << j for j, x in enumerate((*loops, site)))

    for r, p in enumerate(actual):
        assert packed(r) == sum(
            early.bit(p, x) << j for j, x in enumerate((*loops, site))
        )

    def win(pair):
        return cut(packed(pair), packed(pair + 1), range(1, 9), images, 9, 1)

    real = win(0)
    wins = [win(2 + 2 * z) for z in range(32)]
    assert set(wins) == {Fraction(15, 32), Fraction(17, 32)}
    avg = sum(wins) / 32
    assert avg == Fraction(1, 2) and abs(real - avg) == Fraction(1, 32)
    print("physical site", site, "real", real, "synthetic", avg, flush=True)


def run():
    cols, masks, old, residual, slots, start, n = build()
    print("formula", n, len(old), len(residual), flush=True)
    data = source(n, 0, [], [], masks, PAD)
    data[0].extend(tuple(v + OFFSET if v > 0 else v - OFFSET for v in c) for c in old)
    with patch.object(late, "PAD", PAD):
        f, true = late.circuit(400, source=lambda: data)
    size, clauses = f.full()
    a, b = f.pair(true)
    perm, printed = late.rename(size, clauses, Random(847))
    del clauses
    actual = tuple(late.relabel(w, perm) for w in (a, b))
    assert a != b and late.satisfied(printed, *actual)
    print(
        "signed",
        size,
        len(printed),
        "true root",
        data[2],
        "mode",
        perm[OFFSET + 1],
        flush=True,
    )
    model = late.read(size, printed, power=4)
    assert not model.unsafe
    cells, images = late.quotient(model, 256)
    assert (
        all(g.bit_count() == 1 for g in cells)
        and len(images) == 8
        and all(g.bit_count() == 4 for g in images)
    )
    for choice in (0, 3):
        vals, names = substitute(cols, masks, slots, start, n, true, choice)
        symbolic(f, vals, names)
        assert max(t.bit_count() for t in names) == 1
        got = check(printed, perm, vals, names, residual)
        assert got == len(residual)
        print("raw choice", choice, "residual", got, "32 pairs", flush=True)
        score(vals, actual, perm, model.loops, images)
        del vals, names


if __name__ == "__main__":
    gc.disable()
    try:
        run()
    finally:
        gc.enable()
