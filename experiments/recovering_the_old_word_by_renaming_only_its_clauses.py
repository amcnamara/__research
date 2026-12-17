"""An actual diagnostic for the two alternatives on the same print.

Test one moving position and the public variants before and after
the affine shift. In this reduced case the reader uses the odd
old rows to compute its orientation. A single selected component has
an exact response on each slice point after 64 flips, so use a star
of swaps in place of the general noisy decoder.
"""

from fractions import Fraction
from math import comb
from random import Random
from unittest.mock import patch

from the_exterior_keeps_a_short_table_but_hides_its_row import (
    incidence,
    key,
    late,
    old,
    owners,
    parity,
)

N = 37
K = 1 << 5
ALL = (1 << K) - 1


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        F, w = late.circuit(400, source=lambda: data)
    n, rows = F.full()
    words = F.pair(w)
    del F
    perm, R = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(R), flush=True)
    a, b = [late.relabel(i, perm) for i in words]
    assert late.satisfied(R, a, b)
    return n, R, a, b


def combine(i, B):
    out = 0
    for j in key.bits(i):
        out ^= B[j]
    return out


def captured(n, rows):
    T = old.tables(rows)
    ids = owners(T)
    labels = sorted(ids)
    chart = {v: i + 1 for i, v in enumerate(labels)}
    C = [
        tuple((1 if t > 0 else -1) * chart[abs(t)] for t in c)
        for c in rows
        if all(abs(t) in ids for t in c)
    ]
    removed = {tuple(sorted(labels[abs(t) - 1] for t in c)) for c in C}
    for scope in removed:
        del T[scope]
    assert len(C) == 222 and len(removed) == 222
    (g,) = key.guard(T)
    keys, B, pivots = key.projection(T, dict.fromkeys(labels))
    assert labels == keys
    slices = [combine(k, B) for k in range(K)]
    assert len(set(slices)) == K
    motion = [0] * (n + 1)
    for i, t in enumerate(labels):
        motion[t] = 1 << i
    for t in sorted(pivots):
        for j in pivots[t]:
            if t != j:
                motion[t] ^= motion[j]
    del pivots
    for r, m in T.items():
        kind, f, _ = key.INFO[m]
        if kind == "lin":
            u = 0
            for j in f:
                u ^= motion[r[j]]
            assert u in slices
        else:
            assert all(motion[r[j]] in slices for j in f)
    left, right = key.representatives(n, T, g, keys, B, rows, removed)
    del T
    # A distinct public pilot from 89fb47c41 has an all-keys solution.
    J = (236706, 258033, 348630)
    assert combine(7, [left[i] ^ right[i] for i in J]) == ALL
    loops = incidence(n, rows)
    assert len(loops) == 8
    toggle = {i: left[i] ^ right[i] for i in loops}
    assert all(sum(v >> k & 1 for v in toggle.values()) == 4 for k in range(K))
    assert len({tuple(v >> k & 1 for v in toggle.values()) for k in range(K)}) == 8
    fixed = {
        left[t]: t
        for t in range(1, n + 1)
        if left[t] == right[t] and motion[t] in slices
    }
    base = key.right_inverse(labels, B)
    moved = [
        j
        for j in range(1, n + 1)
        if left[j] == right[j] and motion[j] not in slices and j not in ids
    ]

    def lifts():
        for j in moved:
            U = motion[j]
            for a in slices:
                u = U ^ a
                distances = [(u ^ b).bit_count() for b in slices[1:]]
                if min(distances) < 9 or max(distances) > N - 9:
                    continue
                w = left[j]
                for i in key.bits(u):
                    w ^= base[labels[i]]
                if w in fixed and w not in (0, ALL):
                    yield j, u, w, fixed[w]

    j, U, w, alias = next(lifts())
    print(
        "weights",
        sorted(a.bit_count() for a in slices[1:]),
        len(moved),
        len(fixed),
        flush=True,
    )
    print("tap", j, U, w, alias, flush=True)
    assert motion[j] not in slices and motion[alias] in slices
    assert j == 2055 and alias == 1230795 and w == 2573624985
    # In the three-tap comparison use the moving slot, its
    # fixed alias and a loop. With the old mask guessed right the
    # correction cancels. The same variant works at every key.
    assert left[alias] == right[alias] == w
    for delta in toggle.values():
        for guess in (0, 1):
            variant = w ^ (ALL * guess)
            assert ALL ^ ((variant ^ w ^ (ALL * guess)) & delta) == ALL
            assert ALL ^ ((variant ^ w ^ (ALL * (1 - guess))) & delta) != ALL
    meta = (j, alias, left[j], motion[j], base, toggle)
    return labels, B, C, U, w, meta


def high(z):
    return sum(parity(a & z) << a for a in range(K))


def masks(Z):
    v = list(Z.values())
    return [combine(m, v) for m in range(1 << len(v))]


def score(U, w, B, T):
    # One arm uses a uniform loop parity and inspects one loop and
    # a single moving slot in a product. Compare both frozen choices.
    cost = 0
    best = None
    for r in masks(T):
        for i, z in T.items():
            f = r ^ (w & z)
            cost += max(f.bit_count(), (f ^ z).bit_count())
            for a in range(1, K):
                j = r ^ w ^ high(a)
                c = z.bit_count() - 2 * (j & z).bit_count()
                d = K - 2 * j.bit_count()
                if not c or not d or abs(d) == K:
                    continue
                mask = U ^ combine(a, B)
                # We want a visibly imperfect prediction on a central slice.
                sortkey = (abs(d * c), -abs(N - 2 * mask.bit_count()))
                if best is None or best[0] < sortkey:
                    best = (sortkey, i, r, a, c, d, mask)
    bound = Fraction(cost, 256 * 8 * K)
    print("public upper", bound, "actual", Fraction(3, 4), "response", best, flush=True)
    assert bound == Fraction(1225, 2048)
    assert bound < Fraction(3, 4)
    # At every actual point fair parity is overridden to a win
    # on exactly four of the eight loops.
    for k in range(K):
        for bit in (0, 1):
            assert (
                sum(
                    (at(k, r) ^ ((1 ^ bit ^ (bit ^ at(k, r))) & at(k, u)))
                    for r in masks(T)
                    for u in T.values()
                )
                == 1536
            )
    return best[1:]


def translate(C, perm, flip):
    def rename(v):
        j = perm[abs(v) - 1]
        return (j + 1) * (-1 if (v < 0) ^ (flip >> j & 1) else 1)

    return [tuple(map(rename, c)) for c in C]


def at(y, v):
    return v >> y & 1


def old_ok(C, y):
    return all(any(at(abs(v) - 1, y) == (v > 0) for v in c) for c in C)


def act(perm, x):
    return sum(1 << perm[j] for j in key.bits(x))


def sub(perm, x):
    return sum(at(t, x) << j for j, t in enumerate(perm))


def steer(target, mask):
    assert target.bit_count() == mask.bit_count()
    q = list(key.bits(mask))
    z = list(key.bits(((1 << N) - 1) ^ mask))
    return tuple(q.pop() if at(i, target) else z.pop() for i in range(N))


def vectors(B):
    # representatives for a full-rank binary linear map on N old slots
    vs = {0: 0}
    for i in range(N):
        x = 1 << i
        j = key.key(x, B)
        vs.update({k ^ j: v ^ x for k, v in list(vs.items()) if k ^ j not in vs})
    assert len(vs) == 1 << len(B)
    return [vs[k] for k in range(len(vs))]


def extract(v):
    labels, B, C, U, w, meta = v
    _tap, _alias, word, motion, base, T = meta
    loop, r, a, c, d, mask = score(U, w, B, T)
    z = T[loop]
    assert (mask.bit_count(), a, c, d) == (20, 9, 28, 24)
    # Try both values of the hidden offset. Each fixed setting has
    # the indicated uniform-key weight.
    cost = [(r ^ ((w ^ (ALL if i else 0)) & z)).bit_count() for i in (0, 1)]
    assert K - 2 * (r ^ high(a)).bit_count() == 8
    print("slice", Fraction(comb(N, mask.bit_count()), 2**N))
    print(
        "two arms",
        cost,
        "loop",
        loop,
        "wrong shift",
        K - 2 * (r ^ high(a)).bit_count(),
        "scaled",
        Fraction(d, K),
    )
    lifts = [sum(at(k, base[t]) << i for i, t in enumerate(labels)) for k in range(K)]
    shifts = vectors(B + [U])
    calls = 0

    def observe(P):
        nonlocal calls
        perm = steer(P, mask)
        assert sub(perm, mask) == P
        tally = 0
        for b in shifts:
            # These are actual permutations and complementations of the
            # old occurrences. Everything outside these 222 rows is fixed.
            rows = translate(C, perm, b)
            y = old.restore(rows)
            assert old_ok(rows, y)
            calls += 1
            k = key.key(y, B)
            u = at(k, word) ^ parity(motion & (y ^ lifts[k]))
            assert u == at(k, w) ^ parity(U & y)
            # Bit returned by the reader as the correction orientation.
            report = u ^ at(k, r)
            assert at(k, r) ^ ((1 ^ u ^ report) & at(k, z)) == (at(k, r) | at(k, z))
            public = at(k, w) ^ parity(U & y)
            assert at(k, r) ^ ((1 ^ public ^ report) & at(k, z)) == (
                at(k, r) | at(k, z)
            )
            tally += (-1) ** (report ^ parity(mask & b))
        assert abs(tally) == 2 * abs(d)
        return int(tally * d < 0)

    # On this control the complete flip sum gives clean responses on
    # a whole slice. A star of swaps is sufficient.
    basebit = observe(mask)
    inside = list(key.bits(mask))
    outside = list(key.bits(((1 << N) - 1) ^ mask))
    g = {inside[0]: 0}
    for i in outside:
        g[i] = basebit ^ observe(mask ^ (1 << inside[0]) ^ (1 << i))
    for j in inside[1:]:
        g[j] = g[outside[0]] ^ basebit ^ observe(mask ^ (1 << outside[0]) ^ (1 << j))
    x = sum(g[j] << j for j in range(N))
    possible = [x, x ^ ((1 << N) - 1)]
    (out,) = [v for v in possible if old_ok(C, v)]
    assert calls == N * len(shifts)
    print(
        "verified",
        out,
        "mask weight",
        mask.bit_count(),
        "actual renamings",
        calls,
        flush=True,
    )
    return out


def main():
    n, rows, a, b = signed()
    v = captured(n, rows)
    answer = extract(v)
    labels, B, _C, U, w, meta = v
    t, h, *_ = meta
    assert answer == 110402911947
    for z in a, b:
        assert sum(at(i - 1, z) << j for j, i in enumerate(labels)) == answer
        assert at(t - 1, z) == at(h - 1, z) ^ parity(answer & U)
    assert at(h - 1, a) == at(key.key(answer, B), w)


if __name__ == "__main__":
    main()
