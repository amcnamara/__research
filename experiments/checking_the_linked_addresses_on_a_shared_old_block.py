"""Impose the original print's rows AND those of an auxiliary reprint.

These checks couple the prescribed challenges, every prefix in both
orders, and two signed early lists under one symbolic substitution.
Only the actual input has a designated satisfying assignment.
"""

from random import Random
from unittest.mock import patch

import checking_signed_sites_with_two_levels_of_affine_prefixes as two
from checking_signed_sites_with_two_levels_of_affine_prefixes import (
    RAW,
    coordinates,
    desired,
    evaluate,
    extend,
    gm,
    labels,
    tail,
)
from checking_the_old_clauses_under_every_proposed_power_address import (
    PAIRS,
    SYN,
    N,
    check,
    combine,
    early,
    fold,
    late,
)


def projected(P, n, Q):
    # Transpose of the auxiliary running XORs, on all raw rows together.
    out = Q[: n + 1]
    active = 0
    for i in range(n, 0, -1):
        active ^= Q[2 * n + 13 + i]
        out[i] ^= active
    for i in range(n, -1, -1):
        active ^= Q[n + 13 + i]
        if P >> i & 1:
            out[i] ^= active
    return [fold(v) for v in out]


def free_encode(f, joint):
    # Omit one raw share of every constrained aggregate.
    u = 0
    for i in range(joint):
        a = f & 15
        u |= (2 * a + gm.parity(a)) << (5 * i)
        f >>= 4
    return u | (f << (5 * joint))


def measure(V, M, Q):
    # Parallel raw coordinates. A running prefix may only see one free variable.
    v = [Q[0]] * 32
    active = 0
    carry = 0
    for i, col in enumerate(Q[1:], 1):
        if M[i]:
            assert M[i].bit_count() == 1
            if active:
                assert carry == M[i]
            carry = M[i]
            active ^= col
        for j, pair in enumerate(PAIRS):
            assert V[i] & pair in (0, pair)
            if V[i] & pair:
                v[j] ^= col
    assert not active
    return v


def unfold(raw, groups):
    return sum(gm.parity(raw >> (5 * j) & 31) << j for j in range(groups))


def trial(seed, masked, first):
    rng = Random(seed)
    with patch.object(two, "W", 196):
        bits, F, groups, alias, G = two.original()
    n = len(bits) - 1
    h = 3 if masked else 2
    rows = [rng.getrandbits(n + 1) for _ in range(3 if masked else 1)]
    if masked:
        L, C = gm.reprint(n, F, rows)
    else:
        rows.append((2 << n) - 2)
        L, C = tail(n, F, rows[0])
    pos = coordinates(n, len(F), alias, masked)
    width = h + RAW * len(pos[1])
    Q = [rng.getrandbits(RAW) for _ in range(L + 1)]
    target_site = groups[int(first)][2][9][41]
    if masked:
        site = gm.indices(n, len(F), 1)[target_site - 1]
        p, other = gm.locate(n, len(F), rows, site)
        q = rows[p] ^ other
        mapped = [0] * (n + 1)
    else:
        site = 2 * n + 13 + target_site
        q = rows[0] ^ ((1 << target_site) - 2)  # y_j plus x_j
        mapped = projected(rows[0], n, Q)
    joint = 1 if masked else 6
    freebits = 29
    groups0 = (freebits + joint) // 5
    assert 5 * groups0 == freebits + joint
    free = [rng.getrandbits(freebits) for _ in range(n + 1)]
    R = [
        free_encode(free[i], joint) ^ desired(mapped[i]) << 5 ^ ((q >> i) & 1)
        for i in range(n + 1)
    ]
    for i, col in enumerate(R):
        assert unfold(col, joint) == 2 * mapped[i] + (q >> i & 1)

    def coupled(run):
        return [
            v ^ (free[i] << width)
            for v, i in zip(labels(run, rows, Q, pos), run, strict=True)
        ]

    a, ids, runs = groups[int(not first)]
    V = [b * SYN for b in bits]
    V[a] = 0
    M = [0] * len(bits)
    for j, i in enumerate(ids):
        run = runs[j]
        delta, *effects = coupled([i, *run])
        lift, rank = combine(effects)
        assert rank == width + freebits
        V[i] = 0
        M[i] = 1 << j
        for t in early.ones(lift(delta)):
            M[run[t]] = M[i]
    end = runs[-1]
    lift, rank = combine(coupled(end))
    assert rank == width + freebits
    init = evaluate(V, M, rows)
    x = sum(b << (i - 1) for i, b in enumerate(bits[1:], 1))
    real = gm.bake(n, F, rows, x) if masked else None
    if real is None:
        b0 = [SYN * b for b in bits]
        b1, _ = extend(F, rows, evaluate(b0, [0] * len(b0), rows), b0, [0] * len(b0))
        real = sum(1 << (i - 1) for i in range(1, len(b1)) if b1[i])
    assert gm.bit(real, site) ^ (0 if masked else bits[target_site]) == gm.value(q, x)
    perm, signed = late.rename(L, C, Random(seed))
    orig, signed0 = late.rename(n, F, Random(seed + 42))
    weak = [(-i, -i - 1, -i - 2) for i in range(1, N + 1, 3)] if masked else []
    seen = set()

    for y in range(8 if masked else 2):
        target = [(y >> j) & 1 for j in range(h)] if masked else [y, gm.parity(x)]
        U = V.copy()
        for t in early.ones(
            lift(
                sum(
                    (u ^ v) << j
                    for j, (u, v) in enumerate(zip(init, target, strict=True))
                )
            )
        ):
            U[end[t]] ^= SYN
        B, A = extend(F, rows, target, U, M)
        b = measure(B, A, Q)
        f = measure(U, M, free)
        assert len(set(b)) == len(set(f)) == 1
        for z in range(32):
            # Arbitrary raw answers on independent coordinates.
            u = (desired(z) ^ b[z]) << h
            v = (rng.getrandbits(freebits) ^ f[z]) << width
            for t in early.ones(lift(u | v)):
                U[end[t]] ^= PAIRS[z]
        B, A = extend(F, rows, target, U, M)
        b = measure(B, A, Q)
        orig_q = measure(U, M, R)
        assert A[site] == M[target_site] == 0
        for z in range(32):
            assert b[z] == desired(z)
            c = int(bool(B[site] & PAIRS[z])) ^ (0 if masked else bits[target_site])
            assert unfold(orig_q[z], joint) == c + 2 * (0 if masked else z)
            seen.add((c, z))
        for i in early.ones(real):
            B[i + 1] |= 3
        for i in early.ones(x):
            U[i + 1] |= 3
        check(signed, perm, B, A, G + weak)
        check(signed0, orig, U, M, G)
    assert len(seen) == 64
    print(
        seed,
        "masked" if masked else "tail",
        "before" if first else "after",
        rank,
        n,
        L,
        len(signed0),
        len(signed),
        perm[site],
        len(seen),
    )


if __name__ == "__main__":
    for seed in (37, 38):
        for masked in (False, True):
            for first in (False, True):
                trial(seed, masked, first)
