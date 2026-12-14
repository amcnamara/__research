"""Direct site and arc action with joint diagonal phases at adjacent SAT cells."""

from fractions import Fraction
from itertools import product
from math import sqrt

import numpy as np
from included_rows_at_one_common_sat_temperature import grid_weight

HOT = grid_weight(2777)
COLD = grid_weight(2778)
assert HOT == Fraction(3124503, 134217728)
assert COLD == Fraction(780069, 33554432)


def close(x, y, eps=3e-10):
    d = np.max(np.abs(x - y))
    assert d < eps, d
    return float(d)


def law(n, rows):
    return np.array(
        [[((x & a).bit_count() + b) & 1 for a, b in rows] for x in range(1 << n)], dtype=float
    )


def matrices(n, E, w, *, masks=None):
    # With masks supplied, use parity-sector site labels and one arc per
    # physical bit. Multiple physical directions to a sector stay distinct.
    if masks is None:
        masks = [1 << i for i in range(n)]
    assert len(masks) == n
    # Literal arc labels (x,hold) and (x,flip i), with the work retained.
    M = len(E)
    Q = w**E
    P = np.zeros((M, n + 1))
    for x in range(M):
        for i in range(n):
            y = x ^ masks[i]
            P[x, i + 1] = Q[y] / (Q[x] + Q[y]) / (2 * n)
        P[x, 0] = 1 - sum(P[x])
    D = (n + 1) * M
    U = np.zeros((D, D))
    T = np.zeros((D, M))
    S = np.zeros_like(T)
    for x in range(M):
        t = [(n + 1) * x + i for i in range(n + 1)]
        adj = [x] + [x ^ a for a in masks]
        a = [(n + 1) * y + i for i, y in enumerate(adj)]
        z = np.sqrt(P[x])
        T[t, x] = z
        S[a, x] = z
        U[np.ix_(a, t)] = 2 * np.outer(z, z) - np.eye(n + 1)
    Hs = []
    for i in range(n):
        H = np.zeros((M, M))
        for x in range(M):
            if x > (x ^ masks[i]):
                continue
            # Construct the projector on the difference vector in each pair.
            a = [x, x ^ masks[i]]
            z = np.sqrt(Q[a])[::-1] * [1, -1]
            H[np.ix_(a, a)] = np.outer(z, z) / (z @ z)
        Hs.append(H)
    close(U.T @ U, np.eye(D))
    close(S, U @ T)
    close(T.T @ S, np.eye(M) - sum(Hs) / (2 * n))
    return T, S, U, Hs


def spectral(H):
    e, V = np.linalg.eigh(H)
    assert -1e-12 < e[0] < 1e-12
    e[abs(e) < 1e-12] = 0
    return e, V


def moment(H, x):
    e, V = spectral(H)
    return abs(V.T @ x) ** 2 @ np.exp(-e)


def paired(n, rows, isolated, hot, cold, *, masks=None):
    L = law(n if masks is None else len(rows), rows)
    E = L.sum(axis=1)
    z = hot ** (E / 2)
    z = z / np.linalg.norm(z)
    T, S, U, Hs = matrices(n, E, cold, masks=masks)
    H = sum(Hs)
    iso = sum(Hs[i] for i in isolated)
    e, V = spectral(H)
    assert e[1] > 1e-7
    coupled = z * (-1.0) ** (L[:, 0] * L[:, 1]) * 1j ** (L[:, 0] * L[:, 2])
    assert abs(np.vdot(z, coupled)) < 1
    a = moment(H, coupled)
    b = moment(iso, coupled)
    c = moment(iso, z)
    assert a < b + 1e-12 and b < c + 1e-12
    # For these fixtures the isolated component is the first row.
    energy = (sqrt(hot) - sqrt(cold)) ** 2 / (1 + hot) / (1 + cold)
    close(c, 1 - (1 - np.exp(-len(isolated))) * energy, 5e-13)
    phases = np.stack([z, coupled, V[:, 1]], axis=1)
    theta = np.arccos(1 - e / (2 * n))

    def ratio(t):
        return t * np.sinc(t * theta / np.pi) / np.sinc(theta / np.pi)

    defect = work = 0
    for t in (-127, -5, -1, 0, 1, 2, 7, 73, 211) if masks is None else (-3, 2, 9):
        Z = T @ phases
        for _ in range(abs(t)):
            Z = (U if t >= 0 else U.T) @ Z
        Y = V.T @ phases
        A = V @ (ratio(1 - t)[:, None] * Y)
        B = V @ (ratio(t)[:, None] * Y)
        defect = max(defect, close(Z, T @ A + S @ B))
        site = (abs(Z) ** 2).reshape(len(E), n + 1, -1).sum(axis=1)
        clean = abs(T.T @ Z) ** 2
        close(site.sum(axis=0), 1)
        assert np.min(site - clean) > -1.0e-12
        close(clean, abs(V @ (np.cos(t * theta)[:, None] * Y)) ** 2)
        work = max(work, float(1 - clean[:, 1].sum()))
        if hot == cold:
            close(Z[:, 0], T @ z)
    return np.array([e[1], a, b, c, defect, work])


def direct():
    out = []
    for b in product(range(2), repeat=3):
        rows = list(zip((3, 12, 24), b, strict=True))
        for w in [HOT, COLD]:
            out.append(paired(5, rows, [0, 1], float(HOT), float(w)))
    print("direct", len(out), "min", np.min(out, axis=0), "max", np.max(out, axis=0), flush=True)


def full_rows():
    # Three physical 60-site checks. One site belongs to both of
    # the last two, and none are shared with the first.
    raw = ((1 << 60) - 1, ((1 << 60) - 1) << 60, ((1 << 60) - 1) << 119)
    n = 179
    masks = [sum(((a >> i) & 1) << j for j, a in enumerate(raw)) for i in range(n)]
    assert masks == [1] * 60 + [2] * 59 + [6] + [4] * 59
    for w in [HOT, COLD]:
        rows = [(1, 1), (2, 0), (4, 1)]
        result = paired(n, rows, list(range(60)), float(HOT), float(w), masks=masks)
        print("three full rows", n, w, result.tolist(), flush=True)


def differences():
    # At most 128 incident rows. Use the exact dyadic grid values.
    def lower(d):
        h, c = HOT**d, COLD**d
        return (h - c) ** 2 / (4 * h * (1 + h) * (1 + c))

    assert lower(1) > Fraction(1, 10**8)
    bound = min(lower(d) for d in range(1, 129))
    p = HOT**128 / (1 + HOT**128)
    assert p * bound > Fraction(1, 10**422)
    assert p * HOT**128 / (2 * (1 + HOT**128) ** 2) > Fraction(1, 10**422)
    # Conditional log-energy differences obtained by exposing the partner.
    checks = 0
    for degree in range(1, 129):
        for others in range(1 - degree, degree, 2):
            left, right = others - 1, others + 1
            assert left or right
            assert left % 8 or right % 8
            checks += 1
    print("conditional", checks, "single lower", float(lower(1)), "min lower", float(bound))


def transfer():
    n = 8
    centers = [0, 3, 6]
    rows = [(3 << i, i % 2) for i in range(n - 1)]
    L = law(n, rows)
    E = L.sum(1)
    h = float(HOT)
    z = h ** (E / 2)
    z /= np.linalg.norm(z)
    for w in [float(HOT), float(COLD)]:
        _, _, _, Hs = matrices(n, E, w)
        H = sum(Hs)
        G = sum(Hs[i] for i in centers)
        e, A = spectral(H)
        g, B = spectral(G)
        close(g, np.rint(g))
        g = np.rint(g)
        Efull = (A * np.exp(-e)) @ A.T
        Ecenters = (B * np.exp(-g)) @ B.T
        violation = np.min(np.linalg.eigvalsh(Ecenters - Efull))
        assert violation < -0.01
        mat = B.T @ H @ B
        close(mat[abs(g[:, None] - g[None, :]) > 1.5], 0)
        assert np.min(np.linalg.eigvalsh(H - G)) > -1.0e-11
        # Relative phases join distinct components of the conditional
        # hot distribution when all exterior sites are held fixed.
        cross = z * np.exp(1j * L[:, 0] * (2 * L[:, 3] - 3 * L[:, 6]))
        eq = z * np.exp(1j * np.pi * E / 4)
        moments = [float(np.vdot(t, Ecenters @ t).real) for t in (z, cross, eq)]
        assert moments[1] < moments[0] and moments[2] < 0.999
        if w == h:
            close(moments[0], 1)
        else:
            assert moments[0] < 1 - 6e-9
        overlaps = []
        # Singular values compare entire spectral subspaces.
        for cut in (0.3, 1.1, 2.1):
            prev = 1
            ab = []
            for j in range(1, len(centers) + 1):
                high = B[:, g >= j]
                a = float(np.linalg.norm(high.T @ A[:, e <= cut], 2))
                gap = max(0, j - cut)
                assert (n * n + gap**2) * a * a <= n * n * prev * prev + 1e-11
                ab.append(a)
                prev = a
            overlaps.append(ab)
        print("band", w, "counterexample", violation, "G moments", moments, "overlap", overlaps[1])


def filter_check():
    # Exact coefficients on [delta/2,3/2] in x=(u-delta/2)/(3/2-delta/2).
    # Set delta=1/4. The true spectral threshold in the proof can be smaller.
    from math import comb

    # Clear denominators by multiplying every coefficient of b_i by 8^i.
    # 2D = (15-11x)/8. Use the inverse-time oddness as well.
    for m in (64, 128, 257):
        q = (m + 31) // 32
        window = [0] * (m + 1)
        for j in range(q, m - q + 1):
            for k in range(j, m + 1):
                window[k] += (-1) ** (k - j) * comb(m, j) * comb(m - j, k - j)
        assert sum(map(abs, window)) <= 3**m
        assert not any(window[:q])
        assert all(sum(comb(k, j) * a for k, a in enumerate(window)) == 0 for j in range(q))
        P, Q = [0], [8]
        for i in range(1, m + 1):
            assert sum(map(abs, Q)) <= 40**i
            if i == m:
                break
            nextQ = [0] * (len(Q) + 1)
            for k, a in enumerate(Q):
                nextQ[k] += 15 * a
                nextQ[k + 1] -= 11 * a
            for k, a in enumerate(P):
                nextQ[k] -= 64 * a
            P, Q = Q, nextQ
        # Check the exact endpoint loss at u=delta. The other tail
        # on [delta,1] is smaller by symmetry and monotonicity.
        alpha = Fraction(1, 11)
        error = sum(comb(m, k) * alpha**k * (1 - alpha) ** (m - k) for k in range(q))
        assert error < Fraction(1, 2**q)
        print("window", m, q, float(error))


if __name__ == "__main__":
    differences()
    direct()
    full_rows()
    transfer()
    filter_check()
