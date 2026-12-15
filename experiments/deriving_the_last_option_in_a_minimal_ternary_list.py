"""Proof cost of the two minimal forbidden lists on the alternating strip.

No word or impossibility oracle enters the degree calculation. The reader's
column table is used only to check that the two edge polynomials implement
the same transitions at every flux, including nonzero vertical colours.
"""

from itertools import combinations, product

import numpy as np
from keeping_the_first_ternary_reading_without_the_second_pin import masks, quadratic
from quadratic_survival_by_five_blocks_of_ternary_moments import independent, tier
from retaining_a_matching_of_requested_ternary_colours import step
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure,
    packedadd,
    reduce_affine,
)


def factors():
    # Fix the incoming horizontal sum s. Lower readings x and z then
    # determine the other two readings and the middle link.
    count = 0
    for u, v, d, p, q, s, x, z in product(range(3), repeat=8):
        out = (s + u + v + d + p - q) % 3
        y = (s - x) % 3
        B = (x + u + p - z) % 3
        lower = (x + u - p) * (x + u + p + z)
        upper = (s + x + z + v - u - p - d) * (out - z - q)
        actual = step(u, v, d, p, q)[x, y]
        legal = ((z, (out - z) % 3), B) in actual
        assert legal == (lower % 3 == 0 and upper % 3 == 0)
        count += legal
    print("all cyclic transitions", 3**8, count)


def local(d, free=-1, out=None):
    I = np.eye(6 + int(free != -1), dtype=int)
    s = I[0]
    c = I[-1]
    slots = [(1, 2, 0), (0, 0, d), (0, 0, -d)]
    Q = []
    t = s
    for i, (u, v, h) in enumerate(slots):
        x, y = I[i + 1 : i + 3]
        q = I[5] if i == free else 0 * c
        Q.extend(
            [
                (x + u * c, x + y + u * c, 0),
                (t + x + y + (v - u - h) * c, t + (u + v + h) * c - y + q, 0),
            ]
        )
        t = t + (u + v + h) * c - q
    if out is not None:
        Q.append((t - out * c, c, 0))
    C = Closure(len(I) - 1, 3, Q, field=True)

    print("three scalar columns", d, free, out, C.summary())
    if out is not None:
        assert 1 in C.tab
    else:
        assert 1 not in C.tab and C.reduced(masks(np.roll((t - d * c) % 3, 1))) == (
            0,
            0,
        )


def direct(free):
    # Two nonzero indicators per link. Leave one vertical departure
    # unconstrained and require no value of the output horizontal sum.
    H = [(1, 2, 0, 0, 0), (0, 0, 2, 0, 0), (0, 0, 1, 0, 0)]
    n = len(H)
    m = 2 * (5 * n + 3)
    I = np.eye(m + 1, dtype=int)
    c = I[-1]
    R = []
    pairs = []

    def var(a):
        j, k = I[2 * a : 2 * a + 2]
        P = np.array((c - j - k, j, k))
        pairs.extend(combinations(P, 2))
        return P

    A = list(map(var, range(m // 2)))
    x = [A[5 * j] for j in range(n + 1)]
    y = [A[5 * j + 1] for j in range(n + 1)]

    def chip(P):
        return P[1] - P[2]

    def rot(t, a):
        return np.roll(t, a, axis=0)

    def cell(x, h, z, v, w):
        V = rot(v, 2)
        h = rot(h, 1)
        W = rot(w, 1)
        O = np.array([c] * 3)
        u = O - z - w
        f = O - x - W
        q = O - V - f
        R.extend(h + u + q - O)
        for p in (u, f, q):
            pairs.extend(combinations(p, 2))
        for t in ((z, w, u), (V, f, q), (x, W, f), (h, u, q)):
            for col in zip(*t):
                pairs.extend(combinations(col, 2))

    for j, (u, v, d, p, q) in enumerate(H):
        mid, b, t = A[5 * j + 2 : 5 * j + 5]
        zero = np.array([c, c * 0, c * 0])
        cell(rot(x[j], u), rot(zero, p), x[j + 1], mid, b)
        cell(
            rot(y[j], v), rot(mid, d), y[j + 1], A[-1] if j == free else rot(zero, q), t
        )

    B = reduce_affine(np.array(R))
    P = Closure(B.shape[1] - 1, 3, [(a @ B % 3, b @ B % 3, 0) for a, b in pairs])
    z = (chip(x[-1]) + chip(y[-1])) @ B % 3
    Q = quadratic(z, z)
    assert not 1 in P.tab and P.reduced(packedadd(Q, (0, 1))) == (0, 0)
    print("direct native", free, P.summary())


def dual(ops):
    # One block A,R,S,T per column and a global horizontal flux t.
    # The moments R,S,T are independent variables, not actual squares.
    L = len(ops)
    I = np.eye(4 * L + 2, dtype=int)
    t, c = I[-2:]
    A, R, S, T = I[:-2].reshape(L, 4, -1).transpose(1, 0, 2)

    def opt(v, z):
        return np.array([c - z, -z - v, v - z]) % 3

    def rot(p, h):
        return np.roll(p, h, axis=0)

    def cell(x, h, z, V, bot):
        # The bottom right or top left pin fixes the middle component of w.
        r = z + V - x - h
        w1 = c - (z[1] if bot else x[2])
        w = np.array([w1 + r[1], w1, w1 - r[2]])
        O = np.array([c] * 3)
        u = O - z - w
        f = O - x - rot(w, 1)
        q = O - V - f
        assert not ((h + u + q - O) % 3).any() and not ((w.sum(0) - c) % 3).any()
        assert not ((u[1] if bot else f[2]) % 3).any()
        return (w, u, f, q)

    Y = []
    for i, (u, v, b) in enumerate(ops):
        t = t + (u + v + b) * c
        Y.append(opt(t - A[i], S[i]))
    assert not ((t - I[-2]) % 3).any()
    Q = []
    zero = opt(0 * c, 0 * c)
    for i, (u, v, b) in enumerate(ops):
        x = rot(opt(A[i - 1], R[i - 1]), u)
        y = rot(Y[i - 1], v)
        mid = opt(A[i - 1] - A[i] + u * c, T[i])
        X = opt(A[i], R[i])
        Z = Y[i]
        P = cell(x, rot(zero, 1), X, rot(mid, 2), True)
        D = cell(y, rot(mid, 1 + b), Z, rot(zero, 2), False)
        Q.append([X, Z, mid, *P, *D])
    return np.array(Q).reshape(L, 33, -1) % 3


def ops(T):
    return (
        [(0, 0, 0)] * 2
        + [(1, 2, 0)] * (T - 2)
        + [(0, 0, 2), (0, 0, 1)]
        + [(1, 2, 0)] * (T - 2)
    )


D = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 21, 23, 24, 25, 27]


def check(R):
    # In a pair of consecutive columns the 38 retained rows span every
    # Boolean equation on the second one. Check lower terms too.
    U = dual(R)
    n = len(R)
    ranks = set()
    for i in range(n):
        T = U[[(i - 1) % n, i]]
        red = T[:, D].reshape(-1, 4 * n + 2)
        v = (tier(red), tier(np.vstack((red, U[i]))))
        # Keep three variable blocks plus the common flux. Delete the
        # pure flux square so that only these four columns contribute.
        N = U[[(i - 1) % n, i, (i + 1) % n, (i + 2) % n]][:, D].reshape(-1, 4 * n + 2)
        N = N[:, [j % (4 * n) for j in range((i - 1) * 4, (i + 2) * 4)] + [-2]]
        u, j = np.triu_indices(13)
        H = (N[:, u] * N[:, j] % 3)[:, :-1]
        a = len(independent(H.T))
        b = len(independent(np.delete(H, range(19, 38), 0).T))
        ranks.add((i, v, a, b))

        assert a - b == 19 and v == ((38, 38), (38, 38))
    print("window witnesses", n, sorted({(a, b) for _, _, a, b in ranks}))
    return {tuple(R[j % n] for j in range(i - 1, i + 3)) for i in range(n)}


def telescope(m, r):
    T = r * m + 1
    L = 2 * T
    s = T + r + 2
    imp = {L - 1} | set(range(T - r)) | set(range(T + 1, L - r))
    imp -= {5, 6}
    assert len(imp) == L - 2 * r - 2
    for j in [-1, 0, 1, T - 1, T, T + 1]:
        assert (j - s) % L in imp and (j % L in imp or j in {T - 1, T})
    # Reversed slots 5 and 6 cancel exactly, with no guess.
    v = np.zeros(L, dtype=int)
    for j in range(2, T + 2):
        v[(j - s) % L] += 1
        v[j] -= 1
    assert v[5] == v[6] == v[10] == -1
    assert set(np.flatnonzero(v)) <= imp | {5, 6}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    factors()
    for d in (0, 2):
        local(d)
    for free in (0, 1):
        local(2, free, 0)
        direct(free)
    base = check(ops(6))
    assert check(ops(7)) == base
    for m, r in [(3, 26), (5, 28), (7, 30), (83, 108)]:
        telescope(m, r)
    print("distinct windows", len(base))
