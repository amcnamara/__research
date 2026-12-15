"""Numerical tests of the fixed split, the local receiver, and the rank price.

The communication cap is on the product of message dimensions. A public
protocol schedule and the prior are fixed independently of both labels.
"""

from fractions import Fraction
from itertools import product

import numpy as np
from teleporting_the_two_witness_comparison import (
    adj,
    basis,
    bell,
    bottom,
    check,
    eps,
    expect,
    extract,
    matrix,
    prob,
    rng,
    unitary,
    vector,
)


def dense(m):
    cols = np.stack([np.kron(u, np.eye(m)) @ bell(m) for u in basis(m)])
    probabilities = abs(cols @ adj(cols)) ** 2
    check(probabilities, np.eye(m * m))
    return probabilities


def split(a, u):
    """Bob sends his row. Alice sends her column or the mismatch label."""
    A, U = a * a, u * u
    D = A * U
    tell, reply = dense(u), dense(a)
    names = list(product(range(U), range(A - 1)))
    declared = np.array(
        [
            [
                np.array([reply[c if l == i else A - 1, d] for l in range(U)]) @ tell[j]
                for j, d in names
            ]
            for i, c in names
        ]
    )
    check(declared, np.eye(D - U))
    # Duplicate the first label. The same protocol no longer works.
    codes = [*range(len(names)), 0]
    s, b, p = prob(declared[np.ix_(codes, codes)])
    assert b > s * s / (D - U + s)
    print("directions", a, u, len(names), "exact, duplicated pair score", round(p, 9))


def bound():
    # All interior and both equality cases. Rational apart from the
    # separate spectral test below.
    count = ties = 0
    for k in (4, 8, 13, 16, 23, 57):
        t = Fraction(1, k)
        grid = [Fraction(i, 4) for i in range(19)] + [Fraction(k)]
        for x, y in product(set(grid), repeat=2):
            if x > k or x + y == 0:
                continue
            p = (x * y + 1 - t * x) * (x + (1 - t) * y) - (2 - t) ** 2 * x * y
            assert p >= 0
            assert (p == 0) == ((x == 1 and y == 1) or (t * x == 1 and y == 0))
            count += 1
            ties += p == 0
    print("harmonic", count, "ties", ties)


def spectrum(a):
    e, V = np.linalg.eigh(a)
    assert e.min() >= -eps
    return e.clip(min=0), V


def test(rho, E, m):
    """rho[i] is a state on M and Bob. No assumption of a pure input."""
    n = len(E)
    r = len(E[0]) // m
    D = m * m
    S = np.mean(rho, axis=0)
    tauB = np.trace(S.reshape(m, r, m, r), axis1=0, axis2=2)
    for st, e in zip(rho, E, strict=True):
        check(np.trace(st.reshape(m, r, m, r), axis1=0, axis2=2), tauB)
        assert bottom(st) > -eps and bottom(e) > -eps
        assert bottom(np.eye(m * r) - e) > -eps
    tau = np.kron(np.eye(m) / m, tauB)
    w, V = spectrum(tau)
    assert w.min() > 1e-10
    K = (V * np.sqrt(w)) @ adj(V)
    inv = np.linalg.inv(K)
    Ebar = np.mean(E, axis=0)
    s = sum(expect(st, e) for st, e in zip(rho, E, strict=True)) / n
    d = D * expect(S, Ebar)
    # Alice's purifying basis is conjugated. In Bob's coordinates
    # the columns of K in the left eigenbasis give the joint weights.
    f, B = spectrum(inv @ S @ inv)
    g, C = spectrum(D * Ebar)
    weights = abs(adj(B) @ K @ C) ** 2
    f = f[:, None]
    g = g[None, :]

    def avg(t):
        return np.sum(weights * t)

    check(avg(f), 1)
    check(avg(f * g), d)
    defect = d + 1 - 2 * s
    price = D * (1 - s) + d - 1
    assert s <= avg(np.sqrt(f * g)) + eps
    assert avg((f - 1) ** 2 / (1 + f)) <= 2 * (defect + 1 - s) + eps
    # Leave eigenvalues exactly four in place. Roundoff on a tie
    # permits either direction when checking the scalar estimates.
    keep = g[0] <= 4 + 1e-10
    cut = C[:, keep] @ adj(C[:, keep])
    loss = avg(f * (~keep))
    y = avg(g * keep)
    check(y, D * expect(tau, cut @ Ebar @ cut))
    assert y + 6 * loss <= d + 12 * avg((f - 1) ** 2 / (1 + f)) + 3 * defect + eps
    s2 = F = 0
    for st, e in zip(rho, E, strict=True):
        fresh = cut @ e @ cut
        s2 += expect(st, fresh) / n
        F += extract(fresh, st, m) / n
    assert 1 - s2 <= 2 * (1 - s) + 3 * loss + eps
    assert 1 - F <= 28 * price + eps
    return s, d, price, F, 2 * s - D * expect(tau, Ebar), sum(~keep), loss


def missed():
    # A whole unused Bell direction inserted in every yes test.
    # Raw d computed on S is close to one, but replacing S by tau
    # makes it two. Keeping that unused direction loses the bound.
    for m in (3, 4, 6):
        states = [vector(np.kron(u, np.eye(m)) @ bell(m)) for u in basis(m)]
        rho = states[:-1] * 2
        E = [r + states[-1] for r in rho]
        s, d, price, F, before, dropped, loss = test(rho, E, m)
        check(
            [s, d, price, F, before, dropped, loss],
            np.array([1, m * m / (m * m - 1), 1 / (m * m - 1), 1, 0, 1, 0]),
        )
        print(
            "unused yes space",
            m,
            "normalized gap",
            round(price, 8),
            "before and after",
            round(before, 8),
            round(F, 8),
        )
    # Use the extra direction once against the many ordinary ones.
    # It is no longer an unused direction.
    rho = [*rho, states[-1]]
    E = [*E, states[-1]]
    s, d, price, F, _, dropped, loss = test(rho, E, m)
    assert dropped == 1 and loss > 0
    print("occupied clipping", m, "tail cost", round(loss, 8))


def unequal(m):
    # Prior rank r=m-1. Rectangular Weyl isometries on Alice's half
    # deliver m*r orthogonal states. Equality at rank r cannot produce
    # a local Bell fraction above r/m, even with discarded ancillas.
    r = m - 1
    U = np.eye(m)[:, :r]
    states = []
    for i, j in product(range(m), range(r)):
        enc = np.roll(U * np.exp(2j * np.pi * j * np.arange(r) / r), i, axis=0)
        states.append(vector(enc / np.sqrt(r)))
    s, d, price, F, _, _, _ = test(states * 2, states * 2, m)
    # The clipped construction need not attain optimal extraction. An
    # isometric embedding of the ORIGINAL prior attains the rank bound.
    embedding = np.kron(U, U) @ bell(r)
    optimal = abs(bell(m) @ embedding) ** 2
    check(optimal, r / m)
    G = (2 * r / (m + r)) ** 2
    check([s, d, price, F], np.array([1, m / r, 1 / r, G + (1 - m * G / r) / m**2]))
    assert F < optimal
    print(
        "rank",
        r,
        "given",
        m,
        "loss per normalized gap",
        round((1 - optimal) / price, 8),
    )


def diffuse():
    # Mixed priors of different rank from the channel with nonunitary
    # encoding including a discarded environment and binary soft tests.
    count = clipped = 0
    for m, r in ((2, 3), (3, 2), (3, 5), (4, 3)):
        for t in range(4):
            q = matrix(m * r, 2 + t)
            prior = q @ adj(q)
            prior /= np.trace(prior)
            rho = []
            E = []
            for _ in range(2 * m * m + 1):
                enc = unitary(m * 2)[:, :m]
                st = np.kron(enc, np.eye(r))
                st = st @ prior @ adj(st)
                out = np.trace(st.reshape(m, 2, r, m, 2, r), axis1=1, axis2=4).reshape(
                    m * r, m * r
                )
                rho.append(out)
                e, V = spectrum(out)
                diag = rng.uniform(0.15, 0.85, size=len(e))
                if t % 2 == 0:
                    diag = (e > e.max() * 0.06).astype(float)
                E.append((V * diag) @ adj(V))
            s, d, price, F, _, dropped, loss = test(rho, E, m)
            assert 0 <= s <= 1 + eps and d >= s * s - eps and price >= -eps
            assert 0 <= F <= 1 + eps and 0 <= loss <= 1 + eps
            clipped += dropped > 0
            count += 1
    print("mixed purification tests", count, "with cuts", clipped)


if __name__ == "__main__":
    bound()
    for a, u in ((2, 2), (3, 2), (2, 3)):
        split(a, u)
    missed()
    for m in (2, 3, 5, 7):
        unequal(m)
    diffuse()
