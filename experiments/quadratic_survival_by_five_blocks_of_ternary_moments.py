"""A degree-two invariant for the native step-two circulant.

The affine substitution is local on three consecutive blocks. The tests
check the fixed-size rank certificate, then the actual paired signs.
"""

from random import Random

import numpy as np
from one_link_or_two_interior_colours_on_a_single_tour import (
    Closure,
    both,
    close,
    independent,
    key,
    multiple_cubes,
    prepare,
    printed_rows,
    reduce_affine,
    transformed,
    verified,
)
from reading_a_ternary_arc_when_two_negative_links_cancel import cross
from reading_a_ternary_sum_along_a_cycle_of_short_and_long_links import manifest, read
from ternary_cubic_closure_after_the_signed_choice_totals import buckets
from transporting_every_ternary_option_after_crossing_two_links import convert


def matrix(T, eqs):
    # eqs consists of centred affine sums = c, repeated link terms allowed.
    I = np.eye(len(T) + 1, dtype=int)
    rows = [
        sum(I[i] for i in R) - I[-1]
        for j in range(3)
        for R in buckets(T, range(len(T)), j).values()
    ]
    for arcs, c in eqs:
        rows.append(
            sum((i - 2 * (e % 2)) * I[3 * e + i] for e in arcs for i in range(3))
            - c * I[-1]
        )
    return reduce_affine(np.array(rows))


def rows(n, total=1):
    I = np.eye(4 * n + 1, dtype=int)
    c = I[-1]
    b, A, B, W = [np.array(I[j:-1:4]) for j in range(4)]
    a = total * c - b - np.roll(b, 1, axis=0)

    def opt(x, s):
        return [(c - s) % 3, (-s - x) % 3, (x - s) % 3]

    T = []
    for i in range(n):
        w = -(A[i] + B[i] - A[i - 1] - B[i - 2] - b[i - 2] - c)
        p = -a[i] - w
        q = -a[i - 1] - w - c
        r = -b[i] - 2 * c - q
        Q = c - A[i - 1] - W[i] - 2 * w
        t = [
            (a[i], A[i]),
            (b[i] + 2 * c, B[i]),
            (w, W[i]),
            (p, 2 * c - A[i] - W[i]),
            (q, Q),
            (r, 2 * c - B[i] - Q),
        ]
        T.append([u for x, s in t for u in opt(x, s)])
    return np.array(T) % 3


def array(U):
    n = len(U)
    return np.concatenate(
        [U[:, :6].reshape(6 * n, -1), U[:, 6:].reshape(12 * n, -1)], axis=0
    )


def verify_moments(n, total):
    A = [2 * ((j - 1 - b) % n) + b for j in range(n) for b in range(2)]
    T = convert(A, 0, 1, False)
    U = rows(n, total)
    N = array(U)
    I = np.eye(4 * n + 1, dtype=int)
    c = I[-1]
    assert len(independent(np.vstack((N, c)))) == len(I)
    assert all(
        not ((sum(N[i] for i in R) - c) % 3).any()
        for j in range(3)
        for R in buckets(T, range(len(T)), j).values()
    )
    return U


def stub(n, mode, total):
    """Extra homogeneous/affine restrictions used only in the lower bound."""
    b, A, B, W = np.eye(4 * n + 1, dtype=int)[:-1].reshape(n, 4, -1).transpose(1, 0, 2)
    c = np.eye(4 * n + 1, dtype=int)[-1]
    assert total in (1, -1)
    pos = int(total == 1)
    if mode == "a":
        return np.array(
            [
                total * c - b[0] - b[-1],
                A[0],
                -B[0] + B[-1] - pos * (b[-1] + c),
                -A[0] + W[0] - c,
                A[0] + A[1] + B[1] + W[1] - b[-1] - B[-1] - c,
            ]
        )
    if mode == "b":
        return np.array(
            [
                b[-1] - c,
                -A[0] + B[0] - pos * (b[0] + c),
                -B[-2] + A[-1] + pos * (b[-2] + c),
                B[-1],
                -b[0] + A[0] - b[1] + A[1] - B[1] - W[1] - pos * c,
                b[-3] + B[-3] - A[-1] + B[-1] - W[-1] + c,
            ]
        )
    return np.zeros((0, len(c)), int)


def tier(N):
    """Ranks before/after retaining the low-degree columns. Mixed
    quadratic columns are divided by two in both matrices."""
    X = N[:, :-1]
    v = N[:, -1:]
    i, j = np.triu_indices(X.shape[1])
    q = X[:, i] * X[:, j] % 3
    t = np.column_stack([q, (2 * v - 1) * X, v * v - v]) % 3
    return len(independent(q.T)), len(independent(t.T))


def isolate():
    """Seven successive source blocks can meet the five free blocks."""
    U = rows(11)
    V = U[2:9, :, 8:28].reshape(7 * 18, 20)
    i, j = np.triu_indices(20)
    P = V[:, i] * V[:, j] % 3
    Q = np.delete(P, range(2 * 18, 3 * 18), axis=0)
    assert (len(independent(P.T)), len(independent(Q.T))) == (82, 64)
    # The cell at 4 has all its coefficients detected.
    assert not U[[0, 1, 9, 10], :, 8:28].any()


def certificate(n, total):
    U = array(verify_moments(n, total))
    for mode, r, loss in (("free", 0, 0), ("a", 5, 20), ("b", 6, 26)):
        F = reduce_affine(stub(n, mode, total))
        assert F.shape == (4 * n + 1, 4 * n - r + 1)
        if mode != "free":
            # a_0 is raw zero, as is b_{n-1} when centred at one.
            i = 0 if mode == "a" else 3 * (2 * n - 1)
            assert np.array_equal((U[i] @ F) % 3, F[-1])
        assert tier(U @ F % 3) == (18 * n - loss,) * 2
    print("moment certificate", n, total, flush=True)


def ordinary(n):
    A, g, h, e = manifest(n)
    pos = convert(A, g, h, False)
    neg = cross(A, g, h)
    assert neg == convert(A, g, h)
    S = [((e, g, h), 1)]
    for T, eqs in (
        (pos, S),
        (pos, S + [((g,), 0)]),
        (pos, S + [((g, h), 0)]),
        (neg, [((e,), 1)]),
    ):
        N = matrix(T, eqs)
        Q = Closure(N.shape[1] - 1, 2, both(T, N))
        assert 1 not in Q.tab
        if n in (5, 7):
            assert 1 in Closure(N.shape[1] - 1, 3, both(T, N)).tab
    print("ordinary", n, flush=True)


def signs(n, g, h, e, total):
    A = manifest(n)[0]
    T = cross(A, g, h)
    for seed in (37, 38):
        C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
        u = K[key(e, total)]
        if e == 2 * n - 1 and total == 1:
            assert u == K[18 * n - 8]
        W = read(C, u)
        assert (W is False) == (n % 3 != 0)
        B = prepare(C, u)
        if W is not False:
            assert verified(B, W)
        if n <= 11:
            assert close(B.H, [], 2) is not None
            assert (close(B.H, [], 3) is None) == (n % 3 != 0)
            if n % 3 and total == 1 and e == 2 * n - 1:
                assert multiple_cubes(C, B.M, [u]) == 4 * (6 * n - 1)
        print("signed", len(C), seed, u, bool(W), flush=True)


if __name__ == "__main__":
    assert __debug__
    isolate()
    for n in range(5, 12):
        certificate(n, 1)
        certificate(n, -1)
        ordinary(n)
        for total in (1, -1):
            for g, h, e in ((0, 1, 2 * n - 1), (0, 2 * n - 1, 1), (1, 2 * n - 1, 0)):
                signs(n, g, h, e, total)
    for n in (31, 33, 127):
        signs(n, 0, 1, 2 * n - 1, 1)
