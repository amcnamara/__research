"""Proof coordinates and honest signed covers after two reversed links.

All rank comparisons include the internal edges. The labels supplied by
the generator specify maps between two inputs, not a choice procedure.
"""

from random import Random

import numpy as np
from one_link_or_two_interior_colours_on_a_single_tour import (
    FIRST,
    Closure,
    both,
    close,
    cover,
    dimensions,
    f,
    get,
    independent,
    key,
    multiple_cubes,
    pairs,
    prepare,
    printed_rows,
    solutions,
    tour,
    transformed,
    trivial,
    verified,
)
from reading_a_ternary_arc_when_two_negative_links_cancel import cross
from separating_two_arcs_by_a_centred_ternary_change import MISS, neg


def convert(A, g, h, swap=True):
    B = A.copy()
    if swap:
        i, j = B.index(g), B.index(h)
        B[i], B[j] = B[j], B[i]
    T = neg(B)
    for e in range(len(B)):
        i = B.index(e)
        s = -1 if swap and e in (g, h) else 1
        for c in range(3):
            T[3 * e + c] = (3 * e + c, 3 * i + (i % 2 + s * (c - 2 * (e % 2))) % 3, e)
    return T


def images(A, W):
    arcs = []
    for x in W:
        w = []
        for i in range(0, len(x), 2):
            X, Y, Z, T = x[A[i]], x[A[i + 1]], x[i], x[i + 1]
            w.extend(f.STATES[X, (Y + 1) % 3, Z, (T + 2) % 3])
        arcs.append(tuple(x) + tuple(w))
    return np.array(arcs)


def shifted(X, c):
    return (X + c[:, None]) % 3


def check(A, g, h, e, W):
    """X is the all-positive chart, Y the crossed one, on internal colours too."""
    X = images(A, W)
    Y = shifted(X, (X[:, g] + X[:, h]) % 3)
    assert not ((Y[:, g] + Y[:, h]) % 3).any()
    assert np.array_equal(X, shifted(Y, -Y[:, g]))  # anchor g=0
    for U in (X, Y):
        assert np.array_equal(U, images(A, U[:, : len(A)]))
    assert np.array_equal(Y[:, e], (X[:, e] + X[:, g] + X[:, h]) % 3)
    return X, Y


def printed(A, g, h, X, Y, e=None):
    assert convert(A, g, h) == cross(A, g, h)

    def words(R, U):
        offset = np.zeros(U.shape[1], int)
        offset[1 : len(A) : 2] = 2
        labels = (U + offset) % 3
        chosen = (
            (labels[:, :, None] == np.arange(3)).reshape(len(U), -1).astype(np.uint8)
        )
        full = np.stack((chosen, 1 - chosen, 1 - chosen), axis=2).reshape(len(U), -1)
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(R) // 3, R), Random(seed))
            image = np.array([K[j] for j in range(1, len(K) + 1)])
            signed = np.zeros((len(full), len(K) + 1), np.uint8)
            signed[:, abs(image)] = full ^ (image < 0)
            D = np.array(C)
            assert (signed[:, abs(D)] == (D > 0)).any(axis=2).all()
            if e is not None and U is Y:
                literal = K[key(e, 1)]
                assert (signed[:, abs(literal)] == (literal > 0)).all()
                print("requests", len(C), literal, len(U), flush=True)

    words(convert(A, g, h, False), X)
    words(convert(A, g, h), Y)


def ranks(X, Y):
    def forms(U):
        return np.column_stack((np.ones(len(U), int), U, U * U % 3))

    U, V = forms(X), forms(Y)
    return (
        len(independent(U)),
        len(independent(V)),
        len(independent(np.column_stack((U, V)))),
    )


def examples():
    for A, g, h, e, before, after, split in (
        (MISS, 3, 4, 11, (21, 28, 29), (13, 13, 13), [0, 18, 0]),
        (FIRST, 22, 5, 23, (47, 51, 67), (45, 45, 60), [32, 121, 23]),
        (FIRST, 22, 23, 23, (47, 49, 67), (33, 33, 33), [0, 0, 92]),
        (FIRST, 22, 23, 0, (47, 49, 67), (43, 43, 57), None),
    ):
        X, Y = check(A, g, h, e, np.array(solutions(tuple(A))))
        assert ranks(X, Y) == before
        printed(A, g, h, X, Y)
        J = Y[:, e] == 1
        X, Y = X[J], Y[J]
        assert ranks(X, Y) == after
        parts = np.bincount(Y[:, g], minlength=3).tolist()
        if split:
            assert parts == split
        print("ranks", len(A), g, h, e, before, after, parts)
        printed(A, g, h, X, Y, e)


def comparison():
    A = MISS
    for seed in (37, 38):
        T = convert(A, 3, 11)
        C, K, M, _, _, _, F, Y, N = get(T, 33, seed)
        B = prepare(C, K[100])
        assert dimensions(close(B.H, [], 3), 7, 3) == (37, 26)
        assert close(B.H, [], 4) is None
        assert 1 not in Closure(N.shape[1] - 1, 2, both(M.triples, N)).tab
        assert 1 in Closure(N.shape[1] - 1, 3, both(M.triples, N)).tab
        assert 1 in Closure(F.shape[1] - 1, 3, [(v, v, 1) for v in Y @ F % 3], True).tab
        assert multiple_cubes(C, M, [K[100]]) == 188
        W = np.array(solutions(tuple(A)))
        X, Y = check(A, 3, 11, 11, W)
        assert len(Y) == 47 and not Y[:, 11].any()
        printed(A, 3, 11, X, Y)
        T = convert(FIRST, 22, 23)
        D, L = transformed(printed_rows(len(T) // 3, T), Random(seed))
        B = prepare(D, L[208])
        assert verified(B, B.search(3, []))
        print("fixed pair", K[100], L[208])


def growth(k):
    S = [0, 2, 6]
    g, h, e = 22, 5, 23
    A = cover(FIRST, S, k)
    P = FIRST.copy()
    i, j = P.index(g), P.index(h)
    P[i], P[j] = h, g
    for Q in (FIRST, P):
        assert trivial(Q)
        assert len({u // 2 for b in S for u in (b, Q.index(b))}) == 6
        assert len({tuple(sorted([v // 2, a // 2])) for v, a in enumerate(Q)}) == len(Q)
    tour(pairs(A))
    X, Y = check(FIRST, g, h, e, np.array(solutions(tuple(FIRST))))
    for V, u, direction in ((X, (0, 1, 0), 1), (Y, (0, 0, 0), -1)):
        V = V[(Y[:, e] == 1) & (V[:, S] == u).all(axis=1)]
        B = np.array([V[V[:, h] == r, :26][0] for r in (1, 2)])
        rows = []
        for bit in range(2):
            for i in range(k):
                rows.append(
                    np.concatenate([B[bit]] + [B[int(j == i)] for j in range(1, k)])
                )
        T = images(A, np.array(rows))
        Q = shifted(T, T[:, h]) if direction == 1 else shifted(T, -T[:, g])
        if direction == 1:
            Xbig, Ybig = T, Q
        else:
            Xbig, Ybig = Q, T
        assert not Xbig[:, g].any() and (Ybig[:, e] == 1).all()
        assert np.array_equal(shifted(Xbig, Xbig[:, h]), Ybig)

        # Each base/new direction changes at most one other copy.
        def delta(U):
            return (U[k + 1 :] - U[k] - U[1:k] + U[0]) % 3

        assert not delta(T).any() and not delta(T * T).any()
        assert np.array_equal(
            delta(Q * Q)[:, [26 * j + h for j in range(1, k)]] % 3,
            (2 * np.eye(k - 1, dtype=int)) % 3,
        )
        printed(A, g, h, Xbig, Ybig, e)


if __name__ == "__main__":
    assert __debug__
    examples()
    comparison()
    for k in (2, 3, 7, 11):
        growth(k)
