"""A single wrong literal with three unavoidable negative links.

Compare the full option degree with projection, the actual equal/distinct
selector and every single exterior option or interior reading.
"""

from random import Random

import numpy as np
from checking_the_ternary_span_and_two_link_transport import graph, ports
from checking_translated_intervals_on_the_old_ternary_readings import EIGHT
from one_link_or_two_interior_colours_on_a_single_tour import (
    Closure,
    both,
    close,
    extension,
    independent,
    key,
    multiple_cubes,
    prepare,
    printed_rows,
    reduce_affine,
    transformed,
    verified,
)
from quadratic_survival_by_five_blocks_of_ternary_moments import array, matrix, tier
from reading_three_unavoidable_reversals_on_a_ternary_chart import (
    read,
    reversals,
    three,
)
from ternary_cubic_closure_after_the_signed_choice_totals import buckets, get


def labels(A, R):
    I = np.eye(len(A) + 1, dtype=int)
    a = []
    for i in range(0, len(A), 2):
        u, v = A[i : i + 2]
        x, y = I[u] * (1 - 2 * int(u in R)), I[v] * (1 - 2 * int(v in R))
        z, t = I[i : i + 2]
        a.append((x + y - z - t, x - y, z - t))
    return I, np.array(a) % 3


def cycle(r):
    I = np.eye(r + 2, dtype=int)
    C = I[-1]
    T = I[-2]
    S = np.sum(I[:-2], axis=0) + C
    V = reduce_affine(np.array([S]))
    H = (
        np.vstack(
            [T - C, T + C]
            + [f for i in range(r) for f in (I[i] - T, I[(i + 1) % r] + T)]
        )
        @ V
        % 3
    )
    return V, H


def links(W):
    m = len(W) - 2
    T, C = W[-2:]
    P = W[0] - T
    Q = W[0] + T
    a, b = 0, -C - Q
    U = [C, C - Q, C + Q, -C + P]
    for i in range(1, m):
        a, b = T - b - b - W[i], b + W[i]
        U.extend([b, a])
    return U


def chart(n):
    """Long b_j then short a_j. Column -2 of the identity represents the flux."""
    A = graph(n, 2)
    G = (0, 1, 2)
    I, F = labels(A, G)
    W, H = cycle(n - 1)
    X = np.vstack((links(W), W[-1])) % 3
    assert not (F[:, 0] @ X % 3).any()
    assert np.array_equal(X[0], X[-1])
    assert len(independent(X)) == n
    assert reduce_affine(np.vstack((F[:, 0], I[0] - I[-1]))).shape[1] == n
    J = F[:, 1:].reshape(-1, len(I)) @ X % 3
    # Cell order in H is 1, 2, 3, ..., n-1, 0.  The two slopes
    # per cell may have opposite signs. Their squares agree.
    assert all(
        np.array_equal(x, y) or np.array_equal(x, -y % 3)
        for x, y in zip(H, np.roll(J, -2, axis=0))
    )
    return W, X, J


def repeated(k):
    n = 9 * k + 1
    assert k % 3 == 1
    W, X, H = chart(10)
    U = np.vstack([np.tile(W[:-2], (k, 1)), W[-2:]])
    assert not ((sum(U[:-2]) + U[-1]) % 3).any()
    Y = np.vstack((links(U), U[-1])) % 3
    I, F = labels(graph(n, 2), (0, 1, 2))
    assert not (F[:, 0] @ Y % 3).any()
    J = F[:, 1:].reshape(-1, len(I)) @ Y % 3
    for v in Y:
        assert any(not ((v[:-1] - s * w[:-1]) % 3).any() for w in X for s in (1, -1))
    for j in range(n):
        t = j if j < 2 else (j - 2) % 9 + 2
        if t == 10:
            t = 0
        for v, w in zip(J[2 * j : 2 * j + 2], H[2 * t : 2 * t + 2]):
            assert np.array_equal(v, w) or np.array_equal(v, -w % 3)
    print("repeated", n, "cells")


def sloped(H, extras, cells):
    p = H.shape[1] - 1
    n = p + len(cells) + len(extras)
    I = np.eye(n + 1, dtype=int)
    V = I[list(range(p)) + [-1]]
    J = H @ V % 3
    eq = []
    for j, (x, y) in enumerate(zip(J[::2], J[1::2])):
        eq.append((x, y, 0))
        if j not in cells:
            continue
        D = I[p + cells.index(j)]
        eq.extend(
            (a, a, 1)
            for a in (D + I[-1] + x, D + I[-1] - x, D - I[-1] - y, D - I[-1] + y)
        )
    for i, x in enumerate(extras):
        z = I[p + len(cells) + i]
        u = x @ V % 3
        eq.extend(((u - z, u + z, 0), (z, z - I[-1], 0), (u, z - I[-1], 0)))
    C = Closure(n, 3, eq, True)
    return C.summary()


def cube(n):
    I = np.eye(4 * n + 1, dtype=int)
    one = I[-1]
    b, A, B, W = I[:-1].reshape(n, 4, -1).transpose(1, 0, 2).copy()
    b[0] = one
    T = b[-1] - b[1]
    a = T - b - np.roll(b, 1, axis=0)
    a[:3] = [-one - b[1], one + b[-1], b[-1] - b[2]]

    def opt(x, s):
        return [one - s, -s - x, x - s]

    rows = []
    for i in range(n):
        z = b[i]
        t = a[i] + 2 * one
        x = b[i - 2] * (-1 if i in (2, 3) else 1)
        s = -1 if i == 1 else 1
        y = one + s * a[i - 1]
        assert not ((x + y - z - t + one) % 3).any()
        X = B[i - 2]
        Y = (
            A[i - 1]
            + 2 * s * (1 - 2 * s) * (a[i - 1] + 2 * one)
            + (1 - 2 * s) ** 2 * one
        )
        w = -(A[i] + B[i] - X - Y - one)
        p, q, r = -z - w, -x - w - one, -t + x + w + one
        Q = one - X - W[i] - 2 * w
        terms = (
            (z, B[i]),
            (t, A[i]),
            (w, W[i]),
            (p, 2 * one - B[i] - W[i]),
            (q, Q),
            (r, 2 * one - A[i] - Q),
        )
        rows.append([u for x0, v0 in terms for u in opt(x0, v0)])
    return np.array(rows) % 3


def stub(n):
    I = np.eye(4 * n + 1, dtype=int)
    one = I[-1]
    b, A, B, W = I[:-1].reshape(n, 4, -1).transpose(1, 0, 2)
    return np.array(
        [
            b[0],
            B[0] - one,
            one - A[0] + b[1] + B[1],
            -one - b[1] - B[1] + W[1],
            A[1] - A[2] - B[2] + W[2] + b[-1],
            -one - A[0] + B[0] + W[0] - b[1] - b[-2] + B[-2] + A[-1],
            -A[1] + B[-1],
        ]
    )


def bound(n):
    U = cube(n)
    N = array(U)
    I = np.eye(4 * n + 1, dtype=int)
    T = three(graph(n, 2), (0, 1, 2))
    for j in range(3):
        for R in buckets(T, range(len(T)), j).values():
            assert not ((sum(N[i] for i in R) - I[-1]) % 3).any()
    D = reduce_affine(stub(n))
    assert D.shape == (4 * n + 1, 4 * n - 6)
    assert not ((N[1] - I[-1]) @ D % 3).any()
    expected = 18 * n - 32
    assert tier(N @ D % 3) == (expected, expected)
    if n == 11:
        # Cells 3 through 9, projected to the free blocks 3 through 7.
        V = U[3:10].reshape(126, -1)[:, 12:32]
        i, j = np.triu_indices(20)
        L = V[:, i] * V[:, j] % 3
        assert len(independent(L.T)) == 82
        assert len(independent(np.vstack((L[:36], L[54:])).T)) == 64
    print("quadratic rank agreement", n, expected)


def branches(n):
    W, X, J = chart(n)
    m = n - 1
    R = close(J, [], 3)
    assert R is not None and len(R.tab) == m * m + 3 * m
    assert close(J, [], 4) is None
    # Distinct and equal case bit via Q=b_1-1. Check it with no pin first.
    u = W[0] + W[-2]
    z = sloped(J, [u], [])
    assert not z[2]
    for s in (0, 1):
        E = [(a, b, 0) for a, b in zip(J[::2], J[1::2])]
        # Pin u^2=s, eliminating the square name directly.
        assert 1 in Closure(m, 3, E + [(u, u, s)], True).tab
    assert extension(J, [[(1, W[0], W[-2])]])
    assert sloped(J, [X[2], X[-3]], [])[2]
    full = sloped(J, [], list(range(n)))
    assert full[2] == (n == 7)
    assert sloped(J, [u], list(range(n)))[2]
    print("projected, case bit, all slopes", n, R.summary(), z, full)
    if n == 10:
        assert all(not sloped(J, [x], [])[2] for x in X[:-1])
        assert all(not sloped(J, [u], [j])[2] for j in range(n))
        print(
            "no single one of 20 exterior readings squared or case plus one of 10 interior readings"
        )


def raw(C, K, j, expected, seed, n):
    u = K[j]
    B = prepare(C, u)
    log = []
    W = read(C, u, log)
    if expected:
        assert W and verified(B, W)
    else:
        assert W is False
        if n <= 10:
            assert multiple_cubes(C, B.M, [u]) == 4 * (6 * n - 1)
            P = close(B.H, [], 3)
            assert P is not None and len(P.tab) == (n - 1) * (n + 2)
            assert close(B.H, [], 4) is None
    print("reading", n, len(C), seed, u, expected, log[:2])
    return u


def signed(n):
    A, R = graph(n, 2), (0, 1, 2)
    all_triples = list(reversals(ports(A), {i: 1 + int(i in R) for i in A}))
    assert len(all_triples) == 4
    T = three(A, R)
    for seed in (37, 38):
        C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
        u = raw(C, K, key(0, 1), n % 3 != 1, seed, n)
        if n == 7:
            assert u == (316, -138)[seed - 37]
        if n in (7, 10):
            C2, _, M, _, _, _, F, Y, N = get(T, 1, seed)
            assert C == C2
            slopes = Closure(F.shape[1] - 1, 3, [(u, u, 1) for u in Y @ F % 3], True)
            assert (1 in slopes.tab) == (n == 7)
            assert 1 not in Closure(N.shape[1] - 1, 2, both(M.triples, N)).tab
            print("signed slopes", n, seed, slopes.summary())
            # On the same print the centre has a checked word.
            W = read(C, K[key(0, 0)])
            assert W and verified(prepare(C, K[key(0, 0)]), W)
    if n == 7:
        N = matrix(T, [((0,), 1)])
        assert 1 not in Closure(N.shape[1] - 1, 2, both(T, N)).tab
        assert 1 in Closure(N.shape[1] - 1, 3, both(T, N)).tab


def compulsory():
    R = (4, 6, 8)
    T = three(EIGHT, R)
    options = list(reversals(ports(EIGHT), {i: 1 + int(i in R) for i in EIGHT}))
    assert len(options) == 1 and options[0][0] == R
    for seed in (37, 38):
        C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
        assert K[key(6, 1)] == (321, -28)[seed - 37]
        log = []
        W = read(C, K[58], log)
        assert W and verified(prepare(C, K[58]), W)
        assert any(x[0] == "conditional" and x[-2:] == (0, 1) for x in log)
        print("compulsory", seed, K[58], log)


if __name__ == "__main__":
    assert __debug__
    for n in range(7, 12):
        bound(n)
    for n in (7, 10, 13):
        branches(n)
    for k in (1, 4, 7, 10):
        repeated(k)
    compulsory()
    for n in (7, 8, 9, 10, 13, 16, 32, 37, 64, 91):
        signed(n)
