"""Native and slope proof costs when the flux of a two-step cycle is fixed.

Arbitrary ternary charges, both original signed polarities, no case split.
The finite quadratic checks use formal polynomial coefficients modulo 3.
"""

from itertools import product

import numpy as np
from checking_affine_ternary_words_before_and_after_rejoining import (
    affine,
    chart,
    control,
    fixture,
    fluxes,
    index,
    manifest,
    order,
    ordinary,
    original,
    read,
    score,
    shifted,
    solve,
    supplied,
)
from one_link_or_two_interior_colours_on_a_single_tour import multiple_cubes
from quadratic_survival_by_five_blocks_of_ternary_moments import (
    array,
    buckets,
    reduce_affine,
    tier,
)
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure,
    both,
    get,
    packedadd,
)


def moments(T, weights):
    n = len(weights)
    G = {(2 * i): (-T[(i + 1) % n] - weights[i]) % 3 for i in range(n)}
    G.update(
        {
            2 * ((i - 1) % n) + 1: (weights[i] - T[i] - T[(i + 1) % n]) % 3
            for i in range(n)
        }
    )
    I = np.eye(4 * n + 1, dtype=int)
    b, A, B, W = I[:-1].reshape(n, 4, -1).transpose(1, 0, 2)
    c = I[-1]
    a = np.array(T)[:, None] * c - b - np.roll(b, 1, axis=0)

    def opt(x, s):
        return [c - s, -x - s, x - s]

    U = []
    for i in range(n):
        alpha = G[2 * ((i - 1) % n)]
        beta = G[2 * ((i - 2) % n) + 1] - 1
        X = A[i - 1] + 2 * alpha * a[i - 1] + alpha * alpha * c
        Y = B[i - 2] + 2 * beta * (b[i - 2] + 2 * c) + beta * beta * c
        w = -A[i] - B[i] + X + Y + c
        q = -a[i - 1] - alpha * c - w - c
        Q = c - X - W[i] - 2 * w
        U.append(
            [
                z
                for x, s in (
                    (a[i], A[i]),
                    (b[i] + 2 * c, B[i]),
                    (w, W[i]),
                    (-a[i] - w, 2 * c - A[i] - W[i]),
                    (q, Q),
                    (-b[i] - 2 * c - q, 2 * c - B[i] - Q),
                )
                for z in opt(x, s)
            ]
        )
    return np.array(U) % 3, G


def restrictions(U, short):
    n = len(U)
    m = 4 * n
    D = (U[0, 1] - U[0, 2])[None, :] if short else np.eye(m + 1, dtype=int)[-5:-4]
    F = reduce_affine(D)
    L = U[[-2, -1, 0, 1]].reshape(-1, m + 1) @ F % 3
    X = L[:, :-1]
    c = L[:, -1:]
    i, j = np.triu_indices(m - 1)
    H = np.column_stack([X[:, i] * X[:, j], (2 * c - 1) * X, c * (c - 1)]) % 3
    # Keep all of first-degree coefficients
    H = np.column_stack([H[:, : len(i)][:, H[:, : len(i)].any(0)], H[:, len(i) :]])
    I = H.shape[1] - m
    for j in range(I):
        v = np.flatnonzero(H[:, j])
        if len(v):
            a = v[0]
            H = (H - np.outer(H[:, j], H[a] * H[a, j])) % 3
    # All blocks outside [-3,1] are unconstrained by these low rows.
    assert not ((H[:, I:] @ F[8 : m - 12].T) % 3).any()
    Q = reduce_affine(H[:, I:])
    return F @ Q % 3


def rank(A, lead):
    """Highest pivot first. Columns >=lead are the leading block."""
    table = {}
    for f, g in zip(
        np.packbits(A == 1, axis=1, bitorder="little"),
        np.packbits(A == 2, axis=1, bitorder="little"),
    ):
        x, y = int.from_bytes(f, "little"), int.from_bytes(g, "little")
        while x or y:
            k = max(x.bit_length(), y.bit_length())
            if x.bit_length() < k:
                x, y = y, x
            if k not in table:
                table[k] = (y, x)
                break
            x, y = packedadd((x, y), table[k])
    return sum(i > lead for i in table), len(table)


def fast(V):
    X = V[:, :-1]
    c = V[:, -1:]
    i, j = np.triu_indices(X.shape[1])
    H = np.column_stack([c * (c - 1), (2 * c - 1) * X, X[:, i] * X[:, j]]) % 3
    return rank(H, V.shape[1])


def anchored(w, S, short):
    n = len(w)
    U, _G = moments([S] + [0] * (n - 1), w)
    F = restrictions(U, short)
    assert F.shape == (4 * n + 1, 4 * n - 5 + int(short)), (n, short, F.shape)
    V = array(U @ F % 3)
    pivot = 0 if short else 6 * n - 1
    assert np.array_equal(V[pivot], F[-1])
    assert not ((V[pivot // 3 * 3 : pivot // 3 * 3 + 3].sum(axis=0) - F[-1]) % 3).any()
    q = fast(V)
    assert q == (18 * n - 26 + 6 * int(short),) * 2, (w, S, q)
    if n == 5 and S == 1:
        assert q == tier(V)
    return q


def bulk(w):
    n = 11
    U, _G = moments([0] * n, (1, *w, 1, 1, 1))
    V = U[2:9, :, 8:28].reshape(7 * 18, 20)
    i, j = np.triu_indices(20)
    P = V[:, i] * V[:, j] % 3
    Q = np.delete(P, range(36, 54), axis=0)
    return rank(P, 0)[0], rank(Q, 0)[0]


def local():
    R = {bulk(w) for w in product((1, 2), repeat=7)}
    print("bulk", R, flush=True)
    assert R == {(82, 64)}
    for n in range(5, 12):
        seen = 0
        for ww in product((1, 2), repeat=n if n < 11 else 9):
            w = ww if n < 11 else (*ww[:3], 1, 1, *ww[3:])
            for S in range(3):
                anchored(w, S, False)
                anchored(w, S, True)
                seen += 1
        print("all", n, seen, flush=True)


def check_forms(n, G, t):
    """Check the moment identities for genuine shifted incidences."""
    T, L, R = chart(order(n), G, t)
    w = [(L[i] - R[i - 1]) % 3 for i in range(n)]
    U, H = moments(T, w)
    assert all(H[e] == G[e] % 3 for e in range(2 * n))
    N = array(U)
    c = np.eye(4 * n + 1, dtype=int)[-1]
    L = affine(manifest(n)[0], (), G)
    assert all(
        not ((sum(N[i] for i in M) - c) % 3).any()
        for j in range(3)
        for M in buckets(L, range(len(L)), j).values()
    )
    assert len(N) == 18 * n
    return w, sum(T) % 3


def direct():
    from random import Random

    rng = Random(1769)
    tally = [0, 0]
    for n in range(5, 13):
        for _ in range(20):
            # Numerically compare arbitrary balanced charges with actual words.
            D = {i: rng.randrange(3) for i in range(2 * n - 1)}
            D[2 * n - 1] = -sum(D.values()) % 3
            good = {T[0] % 3 for T, _, _ in fluxes(order(n), D)}
            for t in range(3):
                weights, S = check_forms(n, D, t)
                allowed = 0 in weights or S in (0, sum(weights) % 3)
                assert (t in good) == allowed
                tally[int(allowed)] += 1
    print("random charged totals", tally, flush=True)


def trial(n, r, s):
    B, T, e, k = control(n, r)
    C, K, _ = fixture(n, r, s)
    assert T == affine(B, (0, 1), {k: 1})
    missing = (r - 2 * n + 1) % 3 == 0
    G = ordinary(n, r) if r else shifted(n)
    w, total = check_forms(n, G, -1)
    assert all(w) and (total not in (0, sum(w) % 3)) == missing
    for v in range(3):
        u = K[index(e, v)]
        J = original(n, r, v)
        W = read(C, u, [], solve)
        if missing and not v:
            assert W is False and J is None
        else:
            assert (
                supplied(C, K, J) and W and score(C, W) == 0 and W[abs(u)] == int(u > 0)
            )
    label = K[index(e, 0)]
    if n == 8:
        assert label == [84, 318][s - 37]
    if n == 7:
        assert label == [-84, 360][s - 37]
    print("signed", len(C), r, s, label, "miss" if missing else "hit", flush=True)
    if n > 8:
        return
    _, _, M, _, _, _, F, Y, N = get(T, 3 * e + 2, s)
    XY = Y @ F % 3
    assert multiple_cubes(C, M, [label]) == 4 * (6 * n - 1)
    for d in (2, 3):
        A = Closure(F.shape[1] - 1, d, [(f, f, 1) for f in XY], True)
        J = Closure(N.shape[1] - 1, d, both(M.triples, N))
        assert (1 in A.tab) == (1 in J.tab) == (missing and d == 3)
        if n == 8 and d == 2:
            assert len(A.tab) == 47 and len(J.tab) == 268
        print("cap", d, A.summary(), J.summary(), flush=True)


def dense():
    """Charges on many ordinary arcs. Demand one missing and two live colours."""
    from random import Random

    from checking_affine_ternary_words_before_and_after_rejoining import (
        crossed,
        printed_rows,
        transformed,
    )

    rng = Random(176903)
    for n in (5, 7, 8, 16, 31, 66):
        weights = [1, 2] + [rng.randrange(1, 3) for _ in range(n - 2)]
        S = next(i for i in (1, 2) if i != sum(weights) % 3)
        T = [rng.randrange(3) for i in range(n - 1)]
        T.append((S - sum(T)) % 3)
        _, G = moments(T, weights)
        assert {t[0] for t, _, _ in fluxes(order(n), G)} == {
            (T[0] + j) % 3 for j in (1, 2)
        }
        A, g, h, e = manifest(n)
        for a in (0, 1, 2):
            D = dict(G)
            D[g], D[h] = (G[h] - a) % 3, (G[g] - a) % 3
            assert sum(D.values()) % 3 == a
            target = (T[0] + a) % 3
            U = affine(crossed(A, g, h), (g, h), D)
            for seed in (37, 38):
                C, K = transformed(printed_rows(len(U) // 3, U), Random(seed))
                for v in range(3):
                    u = K[index(e, v)]
                    W = read(C, u, [], solve)
                    if v == target:
                        assert W is False
                    else:
                        assert W and score(C, W) == 0 and W[abs(u)] == int(u > 0)
        print("dense", n, sum(G[i] != 0 for i in range(2, 2 * n)), flush=True)


if __name__ == "__main__":
    assert __debug__
    direct()
    dense()
    for n, r in [
        (8, 3),
        (8, 2),
        (8, 0),
        (7, 1),
        (7, 0),
        (5, 3),
        (129, 1),
        (129, 2),
        (129, 0),
    ]:
        for seed in (37, 38):
            trial(n, r, seed)
    local()
