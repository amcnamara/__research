"""Check both denominators of a four-visit block and a physical selector.

Eight roots have only one small block. This tests the identity averaging
over the four translations, and also why the large-size implication from
more than half a response cannot be applied on the small signed case.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from retaining_a_chosen_signed_response_while_pricing_the_fresh_cut import D, bit, old


def fall(L, j):
    return prod(range(L - j + 1, L + 1))


def K(L, i, j):
    return F(
        sum((-1) ** v * comb(i, v) * comb(L - i, j - v) for v in range(j + 1)),
        comb(L, j),
    )


def block(L, t):
    return {
        i: c * F(L**4, comb(4, i) * fall(L, i) * fall(L, 4 - i))
        for i, c in zip((0, 2, 4), (1 - t * t / 2, t, F(-1, 2)), strict=True)
    }


def ideal(L, t, x, y):
    return (1 - t * t / 2) * K(L, y, 4) + t * K(L, x, 2) * K(L, y, 2) - K(L, x, 4) / 2


def small_blocks():
    # The events include every ordering. Repeated sites count zero.
    count = 0
    for L in range(4, 8):
        t = F(3, 5)
        g = block(L, t)
        table = [
            (h, g[i])
            for h in combinations(range(2 * L), 4)
            if (i := sum(j < L for j in h)) in g
        ]
        for x, y in product(range(L + 1), repeat=2):
            mask = (1 << x) - 1 | ((1 << y) - 1) << L
            calc = sum(w * (-1) ** sum(mask >> j & 1 for j in h) for h, w in table)
            assert 24 * calc == L**4 * ideal(L, t, x, y)
            count += 1
    print("distinct block comparisons", count, flush=True)
    for L in (256, 512, 1024):
        # A maximizing half-sign orientation with y^2=1 approaches
        # the prescribed interior peak. No asymptotic optimization
        # assertion about smaller L is needed.
        opts = []
        loss = F(0)
        for t in [F(j, 32) for j in range(8, 25)]:
            assert max(map(abs, block(L, t).values())) <= 1
            i = min(range(L // 2 + 1), key=lambda x, t=t: abs(F(L - 2 * x, L) ** 2 - t))
            gain = ideal(L, t, i, 0)
            assert abs(1 - gain) <= F(20, L)
            loss = max(loss, abs(1 - gain))
            opts.append(i)
        assert len(set(opts)) == 17
        print("peak", L, opts[0], opts[-1], float(loss), flush=True)


def columns(V):
    # At L=4 rescale to keep absolute value at most one.
    g = block(4, F(1, 2))
    assert g == {0: F(252, 27), 2: F(4, 27), 4: F(-144, 27)}
    return [int(27 * g.get((d & V).bit_count(), 0)) for d in D]


def sign(mask, x):
    return (-1) ** old.parity(mask & x)


def test_weights():
    a = columns(90)
    b = columns(45)
    assert a == [0, 0, 0, 4, 0, 0, 0, 4] and b == [4, 4, 4, 4, 0, 4, -144, 0]
    spectra = []
    for p in range(256):
        y = [sign(p, x) for x in D]
        spectra.append(
            (
                -sum(y),
                sum(x * z for x, z in zip(y, a)),
                sum(x * z for x, z in zip(y, b)),
            )
        )
    assert tuple(map(max, zip(*spectra))) == (6, 8, 156)
    assert max(y for y, a, _ in spectra if a == 8) == 4
    assert max(z for y, _, z in spectra if y == 6) == 132
    assert [spectra[i][:2] for i in (6, 22, 74, 90)] == [(6, 0), (0, 8), (2, 0), (4, 8)]
    return a


def selector(tags, perm, a, b):
    # P=6, Q=22, selector parity 76. The other factor is 6 xor 22.
    cells = {p: 0 for p in tags}
    for i in range(8):
        cells[i, i] = ((6 ^ (76 if b else 0) ^ (16 if a else 0)) >> i) & 1
        for j in range(8):
            cells[min(i, j), max(i, j)] ^= (76 >> i) & (16 >> j) & 1
    return sum(1 << (abs(perm[tags[p]]) - 1) for p in cells if cells[p])


def circuit():
    weight = test_weights()
    body, _ = old.circuit(400, source=lambda: old.make_source(0, 506))
    n, rows = body.full()
    perm, signed = old.rename(n, rows, Random(2356))
    print("physical", n, len(rows), flush=True)
    ids = {abs(perm[j]) for j in range(36, 40)}
    pad = {abs(perm[j]) for j in (1, 2)}
    indexes = [
        j
        for j, c in enumerate(signed)
        if any(abs(v) in ids for v in c) and all(abs(v) in ids | pad for v in c)
    ]
    assert len(indexes) == 16
    masks = [selector(body.tags, perm, a, b) for a, b in product(range(2), repeat=2)]
    signs = {}
    for value in range(8):
        source, true, key, _ = old.make_source(value, 506)
        moved = {j + 36 for j in range(3) if value >> j & 1}
        assert sum(tuple(a) != tuple(b) for a, b in zip(source, rows)) == 4 * len(moved)
        assert all(
            tuple(oldrow) == tuple(new)
            or tuple(-v if abs(v) in moved else v for v in oldrow) == tuple(new)
            for oldrow, new in zip(rows, source)
        )
        change = {abs(perm[j]) for j in moved}
        R = signed.copy()
        for u in indexes:
            R[u] = tuple(-s if abs(s) in change else s for s in signed[u])
        lo, hi = (old.relabel(v, perm) for v in body.pair(true))
        assert old.satisfied(R, lo, hi)
        del R
        dx = sum(
            (bit(lo, perm[body.tags[j, j]]) ^ bit(hi, perm[body.tags[j, j]])) << j
            for j in range(8)
        )
        z = key % 8
        assert dx == D[z]
        signs[z] = [sign(P, lo ^ hi) for P in masks]
        assert sum(signs[z]) == sum(sign(P, dx) for P in (6, 22, 74, 90))
    actual = [
        (
            -sum(signs[z][j] for z in range(8)),
            sum(weight[z] * signs[z][j] for z in range(8)),
        )
        for j in range(4)
    ]
    assert sum(x for x, y in actual) == 12 and sum(y for x, y in actual) == 16
    print("ordinary and perturbed components", actual, flush=True)


if __name__ == "__main__":
    small_blocks()
    circuit()
