"""A one-bit dialogue on the old source side of the signed measurement.

No latent orientation, old indices, assignment, key or active list is
supplied to the choice rule. The old side here has parity-recoverable clauses.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from choosing_the_unsaved_old_directions_from_the_public_root import (
    flip,
    groups,
    incidence,
    key,
    late,
    old,
    parity,
)
from the_exterior_keeps_a_short_table_but_hides_its_row import owners


def get_tables(n, rows):
    T = old.tables(rows)
    ids = owners(T)
    names = sorted(ids)
    number = {t: i for i, t in enumerate(names, 1)}
    removed = {r for r in T if ids.issuperset(r)}
    clauses = [
        tuple(number[abs(t)] * (1 if t > 0 else -1) for t in row)
        for row in rows
        if ids.issuperset(map(abs, row))
    ]
    for r in removed:
        del T[r]
    (g,) = key.guard(T)
    off, B, _ = key.projection(T, dict.fromkeys(names))
    assert off == names
    first, second = key.representatives(n, T, g, names, B, rows, removed)
    delta = {i: a ^ b for i, (a, b) in enumerate(zip(first, second)) if i and a ^ b}
    loops = incidence(n, rows)
    V = [
        sum(((delta.get(t, 0) >> j) & 1) << i for i, t in enumerate(loops))
        for j in range(32)
    ]
    queries, index, J = groups(V, B)
    assert (
        len(set(J)) == 8 and all(J) and all(a ^ b ^ c for a, b, c in combinations(J, 3))
    )
    affine = {sum(parity(q & i) << i for i in range(32)): (q, 0) for q in queries}
    affine.update({s ^ (2**32 - 1): (q, 1) for s, (q, b) in list(affine.items())})
    # Allow any nonzero linear root functional, closing the three
    # canonical ones under addition before searching physical taps.
    possible = {
        sum((parity(i & q) ^ b) << i for i in range(32)): (q, b)
        for q in range(1, 32)
        for b in [0, 1]
        if len({(index[i], parity(i & q)) for i in range(32)}) == 8
    }
    assert set(affine) <= set(possible)
    fixed = {t for r, m in T.items() if m.bit_count() == 7 for t in r}
    candidates = [
        t for t in sorted(fixed) if first[t] == second[t] and first[t] in possible
    ]
    trigger = candidates[0]
    q, b = possible[first[trigger]]
    print("common", len(candidates), trigger, q, b, "weights", J, flush=True)
    return names, clauses, B, index, J, loops, trigger, q, b, delta


def row(B, coeff):
    v = 0
    for t in key.bits(coeff):
        v ^= B[t]
    return v


def old_reply(clauses, queries, requests):
    # One simultaneous question, one answer. The chooser never gets
    # the local word or any of the selector readings.
    x = old.restore(clauses)
    i = sum(parity(x & t) << j for j, t in enumerate(queries))
    a, b = requests[i]
    return parity(a & x) ^ b


def routed(n, rows):
    names, clauses, B, index, J, loops, t, q, b, delta = get_tables(n, rows)
    first = old.restore(clauses)
    inv = key.right_inverse(names, B)
    images = []
    for v in range(32):
        x = sum(((inv[i] >> v) & 1) << j for j, i in enumerate(names))
        C = flip(clauses, x ^ first)
        assert key.key(old.restore(C), B) == v
        images.append(C)
    live = {i for i in range(32) if J[index[i]].bit_count() == 4}
    assert len(live) == 24
    signs = Counter()
    for i, C in enumerate(images):
        ans = old_reply(C, [], [(row(B, q), b)])
        assert ans == parity(q & i) ^ b

        # One marked old reading AND one uniformly sampled physical diagonal.
        # Keep both tested positions fixed on substitution.
        def s(j, site, ans=ans):
            if j not in live:
                return 0
            return 1 - 2 * ((ans == parity(q & j) ^ b) and (J[index[j]] >> site & 1))

        actual = F(sum(s(i, h) for h in range(8)), 8)
        fresh = F(sum(s(j, h) for j in range(32) for h in range(8)), 256)
        signs[(i in live, ans, actual, fresh)] += 1
    print("trigger signed", signs, flush=True)
    # Empty versus fair parity after a miss for a separate full-answer control.
    fired = [sum((J[index[i]] >> h) & 1 for i in live) for h in range(8)]
    chosen = {i: min(key.bits(J[index[i]]), key=lambda h: fired[h]) for i in live}
    gaps = []
    for miss in [0, 1]:
        avg = (
            sum(
                F(len(live) - 2 * fired[chosen[i]], 32) + 1
                if i in live
                else F(miss * len(live), 32)
                for i in range(32)
            )
            / 32
        )
        gaps.append(avg)
    print("fired", fired, "fair and empty gaps", gaps, flush=True)
    assert gaps == [F(29, 32), F(35, 32)]
    assert gaps[1] - gaps[0] == F(3, 16)
    assert all(r == 0 and q1 == F(3, 8) for _, _, r, q1 in signs)
    return (
        names,
        first,
        t,
        parity(key.key(first, B) & q) ^ b,
        delta,
        key.key(first, B),
        loops,
        B,
        index,
        J,
        images,
    )


def menu(B, index, J, images):
    rows = [
        next(
            q
            for q in range(1, 32)
            if all(parity(q & i) == (index[i] >> t & 1) for i in range(32))
        )
        for t in range(3)
    ]
    tests = [row(B, q) for q in rows]
    secret = [old.restore(c) for c in images]
    assert all(
        sum(parity(x & w) << i for i, w in enumerate(tests)) == k
        for x, k in zip(secret, index)
    )
    # Eight affine choices on the last two bits.  The exclusion reply for
    # an unused slot is represented by the constant one.
    masks = [a for a in range(256) if a.bit_count() == 4]
    signs = [1, -1]
    mu = sum((3 - sum(t)) ** 4 for t in product(signs, repeat=4)) // 16
    assert mu == 337
    denom = 1 << (2 * 8 * mu - 1).bit_length()
    z = Counter()
    choose = Counter()
    total = [0] * 32
    alt = [0] * 32
    over = 0
    for a in masks:
        f = [1 - 2 * parity(a & j) for j in J]
        v = sum(f[index[i]] for i in range(32) if J[index[i]].bit_count() == 4)
        entries = []
        for j in [0, 1]:
            d = []
            for ell in range(8):
                l = ell >> 1
                c = ell & 1
                dot = sum(
                    (1 - 2 * (parity(i & l) ^ c)) * f[(i << 1) | j] for i in range(4)
                )
                # Coefficients combine by XOR, even at an intersection.
                w = (tests[1] if l & 1 else 0) ^ (tests[2] if l & 2 else 0)
                d.append(((w, c), (3 - dot) ** 4))
            vol = sum(mass for _, mass in d)
            z[vol] += 1
            if vol > 2 * mu * 8:
                d = []
                vol = 0
                over += 1
            d.append(((0, 1), denom - vol))
            entries.append(d)
        for ((p0, g0), u), ((p1, g1), wgt) in product(*entries):
            for idx, x in enumerate(secret):
                # Receiver has sent only these three masks and constants.
                # Evaluate the old side.  Its entire answer is bit y.
                sel = parity(tests[0] & x)
                p, g = ((p0, g0), (p1, g1))[sel]
                y = parity(x & p) ^ g
                choose[sel, y] += 1
                if y == 0:
                    total[idx] += u * wgt * f[index[idx]]
                    alt[idx] += u * wgt * v
    scale = 128 * denom**2
    true = [F(t, scale) for t in total]
    proposed = [F(v, 32 * scale) for v in alt]
    assert all(a < 0 for a in true)
    hits = [i for i in range(32) if J[index[i]].bit_count() == 4]
    mean = sum(true[i] for i in hits) / 32
    fresh = sum(proposed) / 32
    print("weights", z, over, "choices", choose)
    print("true sign before indicator", Counter(true), "fresh", Counter(proposed))
    print(
        "actual with indicator", mean, "versus", fresh, "signed contrast", fresh - mean
    )
    assert (mean, fresh) == (F(-19803, 524288), F(225, 524288))
    assert fresh - mean == F(5007, 131072)


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    H = [r.copy() for r in late.H]
    H[0][1] ^= 32
    with patch.object(late, "H", H), patch.object(late, "PAD", old.PAD):
        program, w = late.circuit(400, source=lambda: data)
    n, rows = program.full()
    words = program.pair(w)
    del program
    perm, renamed = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(renamed), flush=True)
    names, x, t, c, diff, k, loops, B, index, J, images = routed(n, renamed)
    menu(B, index, J, images)
    a, b = [late.relabel(i, perm) for i in words]
    assert late.satisfied(renamed, a, b)
    assert sum(((a >> (i - 1)) & 1) << j for j, i in enumerate(names)) == x
    assert a ^ b == sum(1 << (i - 1) for i, d in diff.items() if d >> k & 1)
    assert ((a >> (t - 1)) & 1) == c and ((b >> (t - 1)) & 1) == c
    assert sum(((a ^ b) >> (h - 1)) & 1 for h in loops) == 4


if __name__ == "__main__":
    signed()
