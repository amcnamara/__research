"""Compare cut and full tilted propagators, including a shared exterior bit."""

from math import sinh

import numpy as np


def cell(index):
    n = round(2.0 ** (28 - (8 * index + 4) / 4096))
    r = 28 * 4096 - 8 * index
    assert 1 << (r - 8) <= n**4096 <= 1 << r
    return n / 2**28


def step(h, t):
    e, v = np.linalg.eigh(h)
    return (v * np.exp(1j * t * e)) @ v.T.conj()


def norm(q):
    return np.linalg.norm(q, ord=2)


def adj(z):
    return z.conj().T


def comm(x, y):
    return x @ y - y @ x


def path(n, w):
    # Bit j is updated by the signed parity errors on the adjacent edges.
    x = np.arange(1 << n)
    jumps = (x ^ (x >> 1) ^ 5) & ((1 << (n - 1)) - 1)
    E = np.array([int(u).bit_count() for u in jumps])
    mass = w**E
    terms = []
    for j in range(n):
        y = x ^ (1 << j)
        a = mass[y] / (mass + mass[y])
        h = np.diag(a)
        h[x, y] = -np.sqrt(a * a[y])
        assert norm(h @ h - h) < 1e-13
        terms.append(h)
    return x, E, terms


def compare(M, M0):
    e, v = np.linalg.eigh(M0)
    assert min(e) > 0.9
    S = (v * e ** (-0.5)) @ adj(v)
    eig = np.linalg.eigvalsh(S @ M @ S)
    return eig


def effect(full, w):
    return adj(full) @ (w[:, None] * full)


def extremes(full, cut, F, lam):
    d = np.exp(-lam * F / 2)
    R = full @ adj(cut)
    W = d[:, None] * R / d
    eig = compare(effect(full, d * d), effect(cut, d * d))
    singular = np.linalg.svd(W, compute_uv=False)
    assert np.max(abs(eig - singular[::-1] ** 2)) < 1e-11
    return np.log(eig[[0, -1]])


def sign(x, mask):
    return np.diag([(-1.0) ** int(word & mask).bit_count() for word in x])


def hadamard(x, site):
    j = 1 << site
    return (sign(x, j) + np.eye(len(x))[x ^ j]) / np.sqrt(2.0)


def speeds(suffix, terms, drops, F0, F1, lam):
    A = [effect(suffix, f) for f in (F0, F1)]
    d = np.exp(-lam * (F0 + F1) / 2)
    D = effect(suffix, d)
    inverse = effect(suffix, 1 / d)
    comms = []
    for j in drops:
        B = 1j * terms[j]
        comms.append([norm(comm(B, a)) for a in A])
        generator = D @ B @ inverse
        left = generator + adj(generator)
        eig = np.linalg.eigvalsh(left)
        slope = norm(comm(B, sum(A)))
        # Each individual score here has diameter one. At most one touched.
        assert max(abs(eig)) <= 2 * sinh(lam / 2) * slope + 1e-12
        assert min(comms[-1]) < 1e-12 and max(comms[-1]) < 0.5 + 1e-12
        if j not in (1, len(terms) - 2):
            assert max(comms[-1]) < 1e-12
        else:
            assert comms[-1][int(j > 1)] > 1e-6
    return np.array(comms)


def redraw(x, E, site, w):
    # Classical interventions act on the dephased site word.
    f = x ^ (1 << site)
    r = w**E
    a = r / (r + r[f])
    P = np.diag(a)
    P[x, f] = a[f]
    assert np.max(abs(P.sum(axis=1) - 1.0)) < 1e-13
    return P


def dilate(x, E, site, w):
    # Unit dilation: retain old bit in a fresh ancilla, then rotate a clean
    # replacement. The probabilities depend on the neighboring bits only.
    n = len(x)
    d = 1 << site
    P = redraw(x, E, site, w)
    U = np.zeros((2 * n, 2 * n))
    for y in x:
        old = bool(y & d)
        z = y & (~d)
        c, s = np.sqrt(P[y, z]), np.sqrt(P[y, z | d])
        U[np.ix_([n * old + z, n * old + z + d], [y, y + n])] = [[c, -s], [s, c]]
    assert norm(adj(U) @ U - np.eye(n * 2)) < 1e-12
    # Coherent replacement leaves amplitudes off the diagonal. Instead
    # copy the new bit into a second ancilla before tracing the work.
    K = U[:, :n].reshape(2, n, n)
    O = np.concatenate([K * ((x & d) == bit)[None, :, None] for bit in [0, d]], axis=0)
    assert np.max(abs(np.einsum("kij,kij->ji", O, O) - P)) < 1e-13
    return O


def many_stages(n, x, E, F, operators, lam, k):
    # Pull the diagonal effect backwards through every dephasing and redraw.
    P = [redraw(x, E, n // 2, cell(j)) for j in (2777, 2778)]
    I = np.eye(len(x))
    w = np.exp(-lam * F)
    series = [(operators[j % 2], P[j % 2] if j % 3 != 1 else I) for j in range(k)]
    raw = cell(2777) ** (E / 2) * np.exp(1j * np.pi * E / 4)
    psi = raw / np.linalg.norm(raw)
    limits = []
    for side in (0, 1):
        m = w
        for pair, T in reversed(series):
            M = effect(pair[side], T @ m)
            m = np.diag(M).real
        # Check against forward evolution on the hot phased state.
        p = abs(series[0][0][side] @ psi) ** 2 @ series[0][1]
        for pair, T in series[1:]:
            p = p @ (abs(pair[side]) ** 2).T @ T
        assert abs(sum(p) - 1.0) < 1e-11
        assert abs(np.vdot(psi, M @ psi) - p @ w) < 1e-11
        limits.append(M)
    return np.log(compare(*limits)[[0, -1]])


def investigate(n):
    x, E, H = path(n, cell(2777))
    _, _, J = path(n, cell(2778))
    Fs = [2 + (x & 1), 5 - (x >> (n - 1))]
    F = sum(Fs)
    drops = sorted({1, 2, n - 3, n - 2})

    # Ball centers 0 and n-1, each with its neighbor. At five sites the
    # middle update touches both balls. At seven the two outer updates
    # meet only in a common exterior bit.
    def cut(h):
        return sum(u for j, u in enumerate(h) if j not in drops)

    t, s = 0.57, -0.89
    P = sign(x, (1 << 0) | (1 << 3) | (1 << 4))
    (F0, C0), (F1, C1) = ops = [(step(sum(h), dt), step(cut(h), dt)) for h, dt in [(H, t), (J, s)]]
    full = F1 @ P @ F0
    base = C1 @ P @ C0
    for lam in (0.01, 0.00001):
        pairs = []
        for u in (0.0, 0.31):
            pairs.extend(speeds(C1 @ P @ step(cut(H), t - u), H, drops, *Fs, lam))
            pairs.extend(speeds(step(cut(J), s + u), J, drops, *Fs, lam))
        assert np.max(pairs) > 0.1
        endpoints = extremes(full, base, F, lam)
        price = 2 * sinh(lam / 2) * (abs(t) + abs(s))
        assert endpoints[0] < 0 < endpoints[1] and max(abs(endpoints)) < price
        print(
            "sites,lambda,max one-term comm,log extrema,price",
            n,
            lam,
            max(map(max, pairs)),
            endpoints,
            price,
        )
        for k in [2, 31]:
            releases = many_stages(n, x, E, F, ops, lam, k)
            assert max(abs(releases)) < price * ((k + 1) // 2)
            print("continuous stages, all-outcome log extrema", k, releases)
    if n == 5:
        # Two interior basis changes are outside the admissible sign pulses.
        bad = hadamard(x, 1) @ hadamard(x, 3)
        illegal = C1 @ bad @ C0
        both = [norm(comm(H[2], effect(illegal, f))) for f in Fs]
        assert min(both) > 1e-3
        print("illegal interior rotations, two commutators", *both)
        # Compare the actual dephasing channel to the complete character mixture.
        D = np.exp(-0.01 * F)
        for L, R in [(F0, F1), (C0, C1)]:
            agg = sum(effect(R @ sign(x, m) @ L, D) for m in range(len(x))) / len(x)
            assert norm(agg - effect(L, np.diag(effect(R, D)).real)) < 1e-12
            # The conditional redraw is applied to the dephased mixture,
            # even though a fixed sign choice can leave coherences.
            kraus = dilate(x, E, n // 2, cell(2777))
            agg = sum(
                effect(R @ K @ sign(x, m) @ L, D) for K in kraus for m in range(len(x))
            ) / len(x)
            P = redraw(x, E, n // 2, cell(2777))
            check = effect(L, P @ np.diag(effect(R, D)).real)
            assert norm(agg - check) < 1e-12
        # A dilation controlled by both frozen bits preserves both scores.
        for K in kraus:
            for f in Fs:
                assert norm(comm(K, effect(C1, f))) < 1e-12


def sharp():
    for d in (1.0, 3.25, 15.0):
        A = np.diag([0.0, d])
        B = 1j * np.array([[0.0, 1.0], [1.0, 0.0]])
        for lam in (1e-5, 0.01):
            w = np.exp(-lam * np.diag(A) / 2)
            R = w[:, None] * B / w
            speed = np.linalg.eigvalsh(R + adj(R))
            limit = 2 * sinh(lam * d / 2) / d * norm(comm(A, B))
            assert max(abs(speed - [-limit, limit])) < 1e-14


if __name__ == "__main__":
    sharp()
    for n in (5, 7):
        investigate(n)
