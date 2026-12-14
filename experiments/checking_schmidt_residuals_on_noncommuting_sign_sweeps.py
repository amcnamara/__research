"""Exact spectral tests with noncommuting true-state Schmidt cuts."""

from fractions import Fraction as F

import numpy as np
from compressing_many_dense_sign_phases_under_a_true_state_tail_bound import (
    State,
    span,
    sweep,
)


def I(d):
    return np.array([[F(i == j) for j in range(d)] for i in range(d)], dtype=object)


def sq(a):
    return sum(v * v for v in a.ravel())


def psd(A):
    # Exact Schur complements, allowing a zero pivot.
    while len(A):
        d = A[0, 0]
        assert d >= 0
        c = A[1:, 0]
        if d == 0:
            assert not any(c)
            A = A[1:, 1:]
        else:
            A = A[1:, 1:] - np.outer(c, c) / d


def project(W, T, tau):
    # Only this call uses the parent sweep.
    info = {"power": 0, "lost": 0, "discarded": 0}
    A, H = span((W.T @ W).tolist(), (T @ T.T).tolist(), tau, info, force=True)
    A, H = np.array(A, dtype=object), np.array(H, dtype=object)
    U = W @ A
    D = W @ T - U @ H @ T
    assert not (U.T @ D).any()
    assert sq(D) == info["lost"]
    psd(tau * tau * I(len(D)) - D @ D.T)
    return U @ H @ T, len(H)


def threshold():
    tau = F(1, 16)
    W = I(8)
    for i in [-1, 0, 1]:
        d = tau / 2 + F(i, 2**80)
        T = I(8) * d
        T[0, 0] = F(1)
        Y, rank = project(W, T, tau)
        print("tie offset", i, "kept", rank, "lost", float(sq(T - Y)))
        assert rank == {-1: 1, 0: 4, 1: 5}[i]
    n = 16
    delta = F(1, n)
    z = delta / 6
    u = n * z * z
    M = I(n + 1) * (2 * z / (1 + u))
    M[0, 0] = (1 - u) / (1 + u)
    assert sq(M) == 1
    proj, count = project(I(n + 1), M, delta)
    assert count == 1 and sq(M - proj) == n * (2 * z / (1 + u)) ** 2
    print("squared true tail", float(sq(M - proj)), "threshold squared", float(delta**2))
    W[:2, :2] = [[F(1, 2), F(1, 2)], [-F(1, 2), F(1, 2)]]
    W[4, 5] = F(1, 4)
    for dy in (8, 16, 64, 128):
        T = I(8) * F(1, 128)
        T[0, 0] = T[1, 0] = F(1)
        T[1, 1] = F(1, 2**dy)
        Y, rank = project(W, T, tau)
        print("bits", dy, "kept", rank, "tail", float(sq(W @ T - Y)))
        assert rank == 1


def inverse(A):
    # Rank of a retained cut is tiny in the exact trajectory below.
    d = len(A)
    B = np.hstack((A, I(d)))
    for j in range(d):
        assert B[j, j] > 0
        B[j] = B[j] / B[j, j]
        for k in range(d):
            if k != j:
                B[k] -= B[k, j] * B[j]
    return B[:, d:]


def explicit(vec, n):
    # Store every prefix explicitly and use the original rational sweep.
    cores = []
    for j in range(n - 1):
        v = I(1 << j)
        m = v * 0
        cores.append((np.hstack((v, m)).tolist(), np.hstack((m, v)).tolist()))
    a, b = vec.reshape((2, -1))
    cores.append((a[:, None].tolist(), b[:, None].tolist()))
    return State(cores)


def dense(v, j, n):
    # Every pair enters the score, followed by a one-site rotation.
    y = v.copy()
    for x in range(1 << n):
        weight = x.bit_count()
        if weight * (weight - 1) // 2 >= 1 + j % 3:
            y[x] *= -1
    a, b = F(3, 5), F(4, 5)
    rot = np.array([[a, b], [-b, a]], dtype=object)
    y = (y.reshape((-1, 2)) @ rot.T).ravel()
    return y[np.arange(len(y)) ^ (2 << (j % (n - 1)))]


def check_step(old2, new2, loss2, res):
    # new² ≤ (old+res)²+loss² without computing square roots.
    diff = new2 - old2 - res**2 - loss2
    assert diff <= 0 or diff**2 <= 4 * res**2 * old2


def repeated():
    n = 4
    m = 8
    eps = F(1, 2)
    alpha = eps / (128 * m * n)
    tau = alpha
    lead = I(1 << n)[0]
    # Rational point on the unit sphere with one larger true Schmidt tail.
    t = I(1 << n)[-1] * (6 * alpha)
    t[9], t[6], t[4] = alpha / 16, -alpha / 11, alpha / 23
    truth = (lead * (1 - sq(t)) + 2 * t) / (1 + sq(t))
    assert sq(truth) == 1
    v = truth.copy()
    stats = {"power": 0, "lost": 0, "discarded": 0, "bond": 0}
    tails = F(0)
    direct = F(0)
    oldproj = None
    transverse = 0
    for j in range(m):
        truth, v, lead = (dense(x, j, n) for x in (truth, v, lead))
        assert sq(truth) == 1 and sq(lead) == 1
        # The first cut of the exact state fails the old rank-one promise:
        # both squared Schmidt coefficients strictly exceed alpha².
        Z = truth.reshape((-1, 2))
        B = Z.T @ Z - alpha**2 * I(2)
        assert B[0, 0] > 0 and B[0, 0] * B[1, 1] > B[0, 1] ** 2
        out = sweep(explicit(v, n), tau, alpha, stats)
        W = I(1)
        for i, (a, b) in enumerate(out.pairs[:-1], 1):
            W = np.vstack([W @ a, W @ b])
            P = W @ inverse(W.T @ W) @ W.T
            assert np.array_equal(P, P.T) and np.array_equal(P, P @ P)
            if i == 2:
                if oldproj is not None and (P @ oldproj - oldproj @ P).any():
                    transverse += 1
                oldproj = P
            S = v.reshape((-1, len(P))).T
            X = truth.reshape(S.T.shape).T
            L = lead.reshape(X.T.shape).T
            Q = L.T @ L
            assert np.array_equal(Q @ Q, Q)
            assert sum(Q.diagonal()) == 1
            loss2 = sq(X - X @ Q)
            if i >= 2:
                # Two complementary suffix columns suffice for the lower bound.
                u = next(k for k in range(L.shape[1]) if L[:, k].any())
                Z = X[:, [u, L.shape[1] - 1 - u]]
                B = Z.T @ Z - (11 * alpha) ** 2 * I(2)
                assert B[0, 0] > 0 and B[0, 0] * B[1, 1] > B[0, 1] ** 2
            tails += loss2
            psd(tau * tau * I(len(P)) - (S - P @ S) @ (S - P @ S).T)
            check_step(sq(S - X), sq(P @ S - X), loss2, tau)
            v = (P @ S).T.ravel()
            direct += tau
            excess = sq(v - truth) - direct**2 - tails
            assert excess <= 0 or excess**2 <= 4 * direct**2 * tails
        got = np.array([out.amplitude(i) for i in range(1 << n)], dtype=object)
        assert sq(got - v) <= alpha**2
        v = got
        direct += alpha
        excess = sq(v - truth) - direct**2 - tails
        assert excess <= 0 or excess**2 <= 4 * direct**2 * tails
    assert transverse == m - 1 and tails < (eps / 32) ** 2
    assert 11 * alpha * m * (n - 2) > eps / 32
    tv = sum(abs(x * x - y * y / sq(v)) for x, y in zip(truth, v)) / 2
    assert 0 < tv < F(673, 10**10)
    assert stats["bond"] == 2 and tails < F(51514, 10**9)
    print(
        "noncommuting",
        transverse,
        "certified sum of squared tail bounds",
        float(tails),
        "loss",
        float(sq(v - truth)),
        "TV",
        float(tv),
        "power/bond",
        stats["power"],
        stats["bond"],
    )


if __name__ == "__main__":
    threshold()
    repeated()
