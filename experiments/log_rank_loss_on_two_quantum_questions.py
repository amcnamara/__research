"""Finite tests of the worst rank loss in the two-Bell-question family.

NumPy and SciPy. Count all internal and unused labels in the score.
No allocation proportional to 63**levels is used in the tridiagonal test.
"""

from math import cosh, log, pi, sqrt, tanh

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq, linear_sum_assignment

rng = np.random.default_rng(1784)
root = brentq(lambda x: x * tanh(x) - 2, 2, 3)
sharp = 2 * pi * pi * root * root / cosh(root)


def near(a, b, tol=2e-9):
    np.testing.assert_allclose(a, b, rtol=0, atol=tol)


def coefficient(a, b, c=1.0):
    return 2 * c * sqrt(a * b) / (a + b) * pi**2 / 2 * log(b / a) ** 2


def sine(bits):
    n = 1 << bits
    x = np.log(np.arange(1, n + 1, dtype=float)) / log(n)
    cumulative = np.r_[0, x - np.sin(2 * pi * x) / (2 * pi)]
    p = np.diff(cumulative)
    assert min(p) > -1e-14
    v = np.sqrt(np.maximum(p, 0))
    near(v @ v, 1.0)
    return v


def extend(v, k):
    return np.repeat(v / np.sqrt(k), k)


def inner(v, k, l):
    if k > l:
        k, l = l, k
    return extend(v, k) @ extend(v[: (len(v) * k + l - 1) // l], l)[: len(v) * k]


def overlaps():
    checks = 0
    for r in [4, 7, 10, 13, 16]:
        v = sine(r)
        n = 1 << r
        h = log(n)
        for a, b in [
            (1, 1),
            (1, 63),
            (1, 62),
            (3, 5),
            (7, 9),
            (1, 4),
            (6, 7),
            (19, 23),
        ]:
            f = inner(v, a, b)
            assert 0 <= f <= 1.00000001
            error = sqrt(max(0, 2 - 2 * f))
            # Test the endpoint of the discretization bound from the proof.
            assert error <= pi * log(b / a) / h + 8 / h**1.5
            if r < 11:
                left = extend(v, a)
                right = extend(v, b)
                near(f, np.dot(left, right[: len(left)]))
                assert (
                    np.dot(np.sort(left)[::-1], np.sort(right)[::-1][: len(left)])
                    + 1e-10
                    >= f
                )
            checks += 1
            if (a, b) in [(1, 63), (7, 9)] and r in (10, 16):
                print(
                    "cell integral",
                    r,
                    a,
                    b,
                    round(f, 10),
                    "log-scaled overlap loss",
                    round((1 - f) * h * h, 9),
                )
    print("literal translated overlaps", checks)


def cross(k, a, b):
    # Exact overlap of the two lists of multiplicities a and b, stored
    # as a symmetric eigenvalue problem on k shared labels.
    iv = np.arange(a * k)
    r = np.zeros((k, k))
    np.add.at(r, (iv // a, iv // b), 1 / sqrt(a * b))
    return (r + r.T) / 2


def assignment(z, u):
    domain = np.repeat(z, len(u))
    amps = np.tile(u, len(z))
    weights = abs(domain[:, None] - domain[None, :]) / 2 * np.outer(amps, amps)
    i, j = linear_sum_assignment(-weights)
    return weights[i, j].sum() / len(z), j


def check_bipartite():
    checks = 0
    for a, b in [(1, 3), (3, 5), (1, 7), (7, 9), (1, 63)]:
        z = np.r_[np.ones(a), -np.ones(b)]
        opt = 2 * sqrt(a * b) / (a + b)
        for k in range(1, 10):
            r = cross(k, a, b)
            vals, vec = np.linalg.eigh(r)
            v = abs(vec[:, -1])
            for u in (v, np.sort(rng.random(k))[::-1], np.ones(k)):
                u = u / np.linalg.norm(u)
                bound = u @ r @ u
                score, _ = assignment(z, u)
                assert score <= opt * vals[-1] + 1e-10
                # Direct involution on the first a*k slots and their opposite
                # partners. The exact optimizer needs no random choices.
                order = np.r_[
                    np.arange(a * k, 2 * a * k),
                    np.arange(a * k),
                    np.arange(2 * a * k, (a + b) * k),
                ]
                labels = np.repeat(z, k)
                amp = np.r_[np.repeat(u, a), np.repeat(u, b)]
                physical = np.sum(np.abs(labels - labels[order]) * amp * amp[order]) / (
                    2 * (a + b)
                )
                near(physical, opt * bound)
                if np.all(np.diff(u) <= 1e-8):
                    near(score, physical)
                else:
                    near(score, opt * vals[-1])
                checks += 1
    print("two sign spectra and physical swaps", checks)


def levels():
    b = 63
    target = coefficient(1, b)
    print("sharp", sharp, "ratio", np.exp(2 * root), "one vs 63", target)
    for k in [1, 2, 3, 10, 100, 1000, 10000]:
        diag = np.zeros(k + 1)
        diag[0] = 1 / sqrt(b)
        off = np.full(k, 0.5)
        off[0] = sqrt((b - 1) / b) / 2
        value = eigh_tridiagonal(
            diag, off, select="i", select_range=(k, k), eigvals_only=True
        )[0]
        if k == 1:
            near(value, np.linalg.eigvalsh(cross(b, 1, b))[-1])
        scaled = (1 - value) * 2 * sqrt(b) / (1 + b) * (k * log(b)) ** 2
        print("rank 63 **", k, "scaled game loss", round(scaled, 8))
        assert scaled < target + 1e-5
    assert scaled > 0.999 * target
    for bits in [6, 8, 12, 16, 24, 40]:
        n = 1 << bits
        a = round(n / (1 + np.exp(2 * root)))
        assert coefficient(a, n - a) <= sharp + 1e-11
    near(coefficient(a, n - a), sharp)


def star():
    # 14 + 9 + 9 local names, peripheral edges of smaller relative weight.
    a, b = 14, 18
    w = (-7 + 1j * sqrt(32)) / 9
    z = np.r_[np.ones(a), np.full(9, w), np.full(9, w.conjugate())]
    near(z.sum(), 0)
    c = sqrt(8 / 9)
    t = np.r_[np.full(a, c * sqrt(b / a)), np.full(b, c * sqrt(a / b))]
    price = 2 * c * sqrt(a * b) / (a + b)
    near(t.mean(), price)
    rho = sqrt(32 / 56)
    assert np.max(abs(z[:, None] - z[None, :]) ** 2 / 4 - np.outer(t, t)) < 1e-10
    checks = 0
    internal = 0
    for k in range(1, 11):
        for u in [np.ones(k), np.arange(1, k + 1, dtype=float), rng.random(k)]:
            u /= np.linalg.norm(u)
            d = 32 * k
            label = np.repeat(z, k)
            amplitudes = np.tile(u, 32)
            fixed, j = assignment(z, u)
            nx = np.arange(d)
            assert fixed < price
            for perm in [j, rng.permutation(d), nx[::-1]]:
                mat = np.eye(d)[perm]
                sym = (mat + mat.T) / 2
                full = (
                    abs(label[:, None] - label[None, :])
                    / 2
                    * np.outer(amplitudes, amplitudes)
                )
                measured = np.sum(sym * full) / 32
                if perm is j:
                    near(measured, fixed)
                t0 = a * k
                sub = sym[:t0, t0:]
                lp = amplitudes[:t0] / sqrt(a)
                rp = amplitudes[t0:] / sqrt(b)
                missed = (1 - sub.sum(axis=1)) @ lp**2 + (1 - sub.sum(axis=0)) @ rp**2
                sq = ((lp[:, None] - rp) ** 2 * sub).sum()
                loss = price - measured
                assert min(sq, missed) > -1e-10
                assert loss >= price / 2 * (sq + (1 - rho) * missed) - 1e-10
                near(
                    loss,
                    price / 2 * (sq + missed)
                    - (sym[t0:, t0:] * full[t0:, t0:]).sum() / 32,
                )
                if perm is j and loss < price / 2 * (sq + missed) - 1e-9:
                    internal += 1
                checks += 1
    print(
        "orthogonal price",
        price,
        "coefficient",
        coefficient(a, b, c),
        "balances",
        checks,
        "optimal assignments using internal edges",
        internal,
    )
    assert internal > 0


def powered_cells():
    tests = 0
    for n in [2, 4, 8, 16]:
        for seed in range(9):
            p = rng.multinomial(128, rng.dirichlet(np.ones(n)), size=n) / 128
            z = np.exp(2j * pi * rng.random(n))
            f = abs(z[:, None] - z[None, :]) / 2
            if seed == 0:
                p[0] = 0
                p[0, 0] = 1
            r = np.sqrt(p * p.T)
            x = np.log(np.divide(p, p.T, out=np.ones_like(p), where=r > 0))
            loss = (f * r * x * x).sum() * pi * pi / (2 * n)
            assert loss <= sharp
            tests += 1
    print("frequency inequalities", tests)
    v = sine(8)
    checks = 0
    for k in [1, 2, 3, 7, 8, 19]:
        for l in [1, 2, 3, 7, 8, 19]:
            rk = len(v) * max(k, l)
            ek = np.zeros(rk)
            el = np.zeros(rk)
            # Literal joint occurrence labels, in the same order on both sites.
            for target, q in [(ek, k), (el, l)]:
                for j, a in enumerate(v):
                    for r in range(q):
                        target[q * j + r] = a / np.sqrt(q)
            near(ek @ el, inner(v, k, l))
            checks += 1
    print("coherently reindexed frequency pairs", checks)


if __name__ == "__main__":
    levels()
    check_bipartite()
    overlaps()
    star()
    powered_cells()
