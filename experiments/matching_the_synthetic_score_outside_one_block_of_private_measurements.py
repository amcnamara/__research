"""A small check on two physical intervals and two blocks of measurements.

The tiny contradicted branches have four trivial residual clauses.
The test concerns the score and all early wires, not degree lower bounds.
"""

import gc
from fractions import Fraction
from itertools import product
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

OFFSET = 8 + early.B
W = 3 + 2 * 25
N = 2 * W + 3
PAD = 3456
ORDERS = ((0, 1), (2, 3))


def instance():
    rng = Random(1882093)
    cols = [rng.getrandbits(25) for _ in range(N + 1)]
    rows = []
    for h in range(2):
        g = 1 + h * W
        # All settings but 000 on the mode and its two hidden inputs
        # are forbidden. At 000 all fillers are fixed to zero.
        rows.extend(
            tuple((g + i) * v for i, v in enumerate(vv))
            for vv in product((-1, 1), repeat=3)
            if min(vv) < 0
        )
        for i in range(25):
            for j in range(2):
                k = g + 3 + 2 * i + j
                cols[k] = 1 << i
                rows.append((g, -k, N))
    rows.extend(
        tuple((N - 2 + i) * v for i, v in enumerate(vv))
        for vv in product((-1, 1), repeat=3)
        if min(vv) < 0
    )
    masks = [
        [sum((v >> (5 * i + j) & 1) << p for p, v in enumerate(cols)) for j in range(5)]
        for i in range(5)
    ]
    return rows, cols, masks


def indices():
    # The five individual chains, then all five aggregate prefixes,
    # repeated once for each of the five measured bits of the layout.
    loc = {}
    t = OFFSET + N + 5
    for i in range(5):
        for j in range(5):
            for p in range(N + 1):
                t += 1
                loc[t] = (i, j, p)
        for j in range(5):
            t += 1
            loc[t] = (i, j, None)
    return loc


def candidate(cols, h, block, address, coins):
    a, b = ORDERS[block]
    g = 1 + h * W
    # 32 free input bits. Two residual Boolean inputs, one free
    # share per aggregate, and one filler kernel direction per chain.
    w = 1 | (coins & 3) << 1
    desired = cols[0]
    for i in range(5):
        if coins >> (2 + i) & 1:
            desired ^= (1 << (5 * i + a)) | (1 << (5 * i + b))
        if (address ^ fold(cols[0])) >> i & 1:
            desired ^= 1 << (5 * i + b)
    assert fold(desired) == address
    change = desired ^ cols[0]
    for j in support(w):
        change ^= cols[g + j]
    for i in range(25):
        flip = coins >> (7 + i) & 1
        w |= (flip | ((flip ^ (change >> i & 1)) << 1)) << (3 + 2 * i)
    return w << (g - 1)


def affine(cols, masks, h, block, true):
    def value(a, f):
        _, val, image, _ = source(
            N, candidate(cols, h, block, a, f), [], [], masks, PAD
        )
        assert image == a
        return val

    V = [0] + [3 * (true >> i & 1) for i in range(PAD)]
    M = [0] * (PAD + 1)
    zero = value(0, 0)
    for j in range(32):
        for i in support(value(0, 1 << j) ^ zero):
            M[1 + i] |= 1 << j
    for z in range(32):
        for i in support(value(z, 0)):
            V[1 + i] |= PAIRS[z]
        coins = Random(701 + z).getrandbits(32)
        again = value(z, coins)
        assert all(
            (again >> (i - 1) & 1)
            == ((V[i] >> (2 + 2 * z) & 1) ^ ((M[i] & coins).bit_count() & 1))
            for i in range(1, PAD + 1)
        )
    return V, M


def early_check(V, M, h, block, z):
    # For each single early tap, the reserved chain is chosen within
    # this block and avoids a private observation. Another tap can
    # simultaneously read an arbitrary differing late tag.
    first, last = ORDERS[block]
    g = 1 + h * W
    exceptional = set(range(OFFSET + g, OFFSET + g + W))
    loc = indices()
    observation = range(OFFSET + 1, max(loc) + 1)
    nfree = 0
    shifts = set()
    for t in observation:
        i, j, p = loc.get(t, (0, -1, 0))
        if j >= 0:
            if p is None:
                if first <= j < last:
                    exceptional.add(t)
            elif first <= j <= last or g <= p < g + W:
                exceptional.add(t)
        true = V[t] & 1
        # Reserve at the last index except to avoid a private tap.
        reserved = first if p is not None and j == last else last
        adjusted = {
            (V[t] >> (2 + 2 * a) & 1)
            ^ int(p is None and j >= reserved and ((a ^ z) >> i & 1))
            for a in range(32)
        }
        # Either a private nonzero mask is uniform at every address
        # or the hidden reading after this correction is fixed.
        if M[t]:
            nfree += 1
        else:
            assert len(adjusted) == 1
        if M[t] or adjusted != {true}:
            shifts.add(t)
            assert t in exceptional
    assert nfree > 0
    print(
        "taps",
        h,
        block,
        len(observation),
        len(exceptional),
        len(shifts),
        nfree,
        flush=True,
    )
    return exceptional, shifts


def physical_score(V, M, h, block, perm, loops, images, z):
    reverse = {abs(v): (i, v < 0) for i, v in enumerate(perm[1:], 1)}

    def physical(x, slot):
        i, flip = reverse[abs(x)]
        assert not M[i]
        return ((V[i] >> slot) & 1) ^ flip ^ (x < 0)

    def rate(x, base=0):
        # Each selected common bit and the changing diagonal are
        # evaluated on both words, retaining the public signs.
        def at(slot):
            return sum(physical(a, slot) << j for j, a in enumerate(loops)) | x << 8

        return cut(at(base), at(base + 1), range(1, 9), images, 9, 1)

    p0, p1 = rate(0), rate(1)
    assert (p0, p1) == (Fraction(17, 32), Fraction(15, 32))
    for u in range(32):
        assert (rate(0, 2 + 2 * u), rate(1, 2 + 2 * u)) == (p0, p1)
    for g in (0, 1):
        key = perm[OFFSET + 1 + g * W]
        assert {physical(key, p) for p in (0, 1)} == {0}
        assert {physical(key, p) for p in range(2, 66)} == {int(g == h)}
        print("mode", h, block, key, p0, rate(g == h), flush=True)
    # Aggregate partial after the second chain in the first bit.
    key = perm[next(i for i, pos in indices().items() if pos == (0, 1, None))]
    if block == 1:
        x = physical(key, 0)
        assert {physical(key, p) for p in range(2, 66)} == {x}
        wrong = [x ^ ((u ^ z) & 1) for u in range(32)]
        assert sum(v != x for v in wrong) == 16
        assert sum((p0, p1)[v] for v in wrong) / 32 == Fraction(1, 2)
        print(
            "fixed prefix",
            key,
            (p0, p1)[x],
            "other reserve",
            Fraction(1, 2),
            flush=True,
        )


def main():
    rows, cols, masks = instance()
    data = source(N, 0, [], [], masks, PAD)
    data[0].extend(
        tuple((OFFSET + abs(i)) * (1 if i > 0 else -1) for i in c) for c in rows
    )
    with patch.object(late, "PAD", PAD):
        f, true = late.circuit(400, source=lambda: data)
    size, clauses = f.full()
    perm, printout = late.rename(size, clauses, Random(847))
    del clauses
    actual = tuple(late.relabel(w, perm) for w in f.pair(true))
    assert actual[0] != actual[1] and late.satisfied(printout, *actual)
    print("signed", size, len(printout), data[2], flush=True)
    model = late.read(size, printout, power=4)
    assert not model.unsafe
    cells, images = late.quotient(model, 256)
    assert tuple(g.bit_length() for g in cells) == model.loops
    assert all(g.bit_count() == 1 for g in cells)
    assert len(images) == 8 and all(v.bit_count() == 4 for v in images)
    residual = list(product((-1, 1), (-2, 2)))
    classes = {}
    shifted = {}
    for h, block in product(range(2), repeat=2):
        V, M = affine(cols, masks, h, block, true)
        classes[h, block], shifted[h, block] = early_check(V, M, h, block, data[2])
        symbolic(f, V, M)
        assert check(printout, perm, V, M, residual) == 4
        physical_score(V, M, h, block, perm, model.loops, images, data[2])
        del V, M
    assert not set.intersection(*classes.values())
    overlap = classes[0, 0] & classes[1, 1]
    assert len(overlap) == 2 * 5 * 2 * W
    both = shifted[0, 0] & shifted[1, 1]
    assert both and both <= overlap
    print("aligned overlap", len(overlap), len(both), perm[min(both)], flush=True)


if __name__ == "__main__":
    gc.disable()
    try:
        main()
    finally:
        gc.enable()
