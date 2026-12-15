"""Physical coherent placement and two separate local erasures.

Small dense state checks use an exact spectral rotation as an audit only.
The players in the construction estimate phases by controlled gates.
"""

from functools import lru_cache
from itertools import product
from math import comb, prod, sqrt

import numpy as np


def powers(A, m):
    out = np.eye(1)
    for _ in range(m):
        out = np.kron(out, A)
    return out


def placement(z, m, rng):
    """Physical Bell registers in the name basis. Initial question is in slot zero."""
    n = len(z)
    Q = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
    U = (Q * z) @ Q.conj().T
    R = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
    b = powers(Q, m)
    rest = np.eye(n ** (m - 1))
    ids = np.arange(n**m).reshape([n] * m)
    bag = np.array(list(product(range(n), repeat=m)))
    traces = []
    for question in (R, R @ U):
        state = np.kron(R.conj().T @ question, rest)
        branches = []
        for r in range(m):
            change = ids.swapaxes(0, r).reshape(-1)
            # Alice and Bob both swap their own half, then express in conjugate bases.
            branches.append(b.conj().T @ state[change, :][:, change] @ b)
        branches = np.array(branches)
        diag = np.diagonal(branches, axis1=1, axis2=2).T.copy()
        assert np.allclose(branches, np.array([np.diag(col) for col in diag.T]))
        traces.append(diag)
    assert np.allclose(traces[0], 1)
    assert np.allclose(traces[1], z[bag])
    # Reading the position first gives exactly the same table of probabilities.
    assert np.allclose(abs(traces[0]) ** 2, abs(traces[1]) ** 2)
    return bag


def signs(estimated):
    c = (1 - estimated.conj()[:, None] * estimated[None, :]) / 2
    unit = np.ones_like(c)
    np.divide(c.conj(), abs(c), out=unit, where=abs(c) > 1e-13)
    return unit, abs(c)


def frequency_plan(w, K):
    return cached(tuple(w), K)


@lru_cache(maxsize=256)
def cached(w, K, steps=1800):
    w = np.array(w)
    """Floating point conditional gradients for small examples."""
    _, c = signs(w)
    m = len(w)
    R = np.ones_like(c) / m
    row = np.arange(m)
    for t in range(steps):
        P = 0.9999 * R + 0.0001 / m
        best = np.argmax(c * np.sqrt(P.T / P), axis=1)
        eta = 2 / (t + 2)
        R *= 1 - eta
        R[row, best] += eta
    x = K * (0.9999 * R + 0.0001 / m)
    counts = np.floor(x).astype(int)
    for i in range(m):
        cols = np.argsort(counts[i] - x[i])[: K - sum(counts[i])]
        counts[i, cols] += 1
    assert np.all(counts.sum(axis=1) == K)
    return counts


def label_overlap(k, l, L):
    if k == l:
        return 1.0
    return (1 - 1 / L) ** (int(k > 1) + int(l > 1))


def prediction(z, w, counts, L):
    """Actual phases z, angles used by both players w."""
    K = sum(counts[0])
    V, _ = signs(w)
    shift = np.array(
        [
            [label_overlap(int(a), int(b), L) for a, b in zip(row, col, strict=True)]
            for row, col in zip(counts, counts.T, strict=True)
        ]
    )
    M = V * shift * np.sqrt(counts * counts.T) / K
    e = np.ones(len(z))
    return (np.vdot(e, M @ e).real / len(z), np.vdot(z, M @ z).real / len(z))


def slots(counts):
    return [
        [(j, r, int(k)) for j, k in enumerate(row) for r in range(k)] for row in counts
    ]


def isometry_image(i, index, levels, routing):
    """Output of one party. A level carries its length and the actual base-k word."""
    j, occ, k = routing[i][index]
    out = list(levels)
    if k > 1:
        s, word = out[k - 2]
        out[k - 2] = (s + 1, k * word + occ)
    else:
        assert k == 1 and occ == 0
    return i, j, tuple(out)


def physical(z, x, y, K, L):
    """Allow disagreement. Keep *all* local labels and levels on both sides."""
    va, _ = signs(x)
    rows, cols = frequency_plan(x, K), frequency_plan(y, K)
    a, b = slots(rows), slots(cols)
    m = len(z)
    axes = [[(s, w) for s in range(L) for w in range(k**s)] for k in range(2, K + 1)]
    psi = {}
    for i in range(m):
        for index in range(K):
            for levels in product(*axes):
                u, v = (isometry_image(i, index, levels, routing) for routing in (a, b))
                amp = 1 / sqrt(
                    m * K * prod(L * k**s for k, (s, _) in enumerate(levels, 2))
                )
                assert (u, v) not in psi
                psi[u, v] = amp
    assert abs(sum(p * p for p in psi.values()) - 1) < 1e-10
    c0 = c1 = 0j
    for ((i, j, e), (k, l, f)), amp in psi.items():
        target = ((j, i, e), (l, k, f))
        val = amp * psi.get(target, 0.0) * va[j, i]
        c0 += val
        c1 += val * z[i] * z[j].conj()
    assert abs(c0.imag) + abs(c1.imag) < 1e-10
    if np.allclose(x, y):
        assert np.allclose([c0, c1], prediction(z, x, rows, L))
    return float((c0.real - c1.real) / 2)


def phase_law(turn, W, bins, shift):
    """Exact finite Fourier measurement with W controlled powers and a public shift."""
    a = np.exp(2j * np.pi * turn * np.arange(W))
    p = abs(np.fft.fft(a) / W) ** 2
    idx = np.floor(bins * ((np.arange(W) / W - shift) % 1)).astype(int)
    return np.bincount(idx, weights=p, minlength=bins)


def noisy(turns, W, bins, shift, K, L):
    z = np.exp(2j * np.pi * np.array(turns))
    lut = np.exp(2j * np.pi * (shift + (np.arange(bins) + 0.5) / bins))
    options = []
    for tags in product(range(bins), repeat=len(z)):
        w = lut[list(tags)]
        probs = []
        for s in (1, -1):
            probs.append(
                prod(
                    phase_law(t * s, W, bins, shift)[j]
                    for t, j in zip(turns, tags, strict=True)
                )
            )
        options.append((w, probs))
    weights = np.zeros(3)
    ans = np.zeros(2)
    for j, (x, p) in enumerate(options):
        for k, (y, q) in enumerate(options):
            score = physical(z, x, y, K, L)
            ans += p[0] * np.array(q) * score
            weights += [p[0] * q[0], p[0] * q[1], p[0] * q[0] * (j == k)]
    assert np.allclose(weights[:2], 1)
    return [*map(float, ans), float(1 - weights[2])]


def score(true, estimates, K, L):
    counts = frequency_plan(estimates, K)
    a, b = prediction(true, estimates, counts, L)
    return (a - b) / 2


def two_bins():
    for m in (2, 4, 8, 32, 128, 512):
        ordinary = optimal = 0.0
        for k in range(m + 1):
            p = comb(m, k) / 2**m
            ordinary += p * 2 * min(k, m - k) / m
            optimal += p * 2 * sqrt(k * (m - k)) / m
        print("signs", m, "flat", round(ordinary, 8), "arbitrary", round(optimal, 8))
        assert ordinary <= optimal + 1e-10 and 1 - optimal <= 1 / m + 1e-12


def example():
    # The nonconstant prices on two triangles and one 2-cycle.
    t = np.array([0, 0, 0, 0.5, 1 / 3, 1 / 3, 2 / 3, 2 / 3])
    z = np.exp(2j * np.pi * t)
    exact = 25 * sqrt(3) / 48
    for K, L in [(4, 8), (16, 32), (64, 128), (1024, 2048), (8192, 65536)]:
        val = score(z, z, K, L)
        print("eight", K, L, round(val, 10))
        assert val <= exact + 1e-9
    assert val > (1 + 3 * sqrt(3) / 2) / 4


def simulate():
    rng = np.random.default_rng(1755)
    count = 0
    for n, m in [(2, 4), (3, 3), (4, 2), (5, 3)]:
        for _ in range(3):
            z = np.exp(2j * np.pi * rng.random(n))
            bag = placement(z, m, rng)
            for row in bag[:: max(1, len(bag) // 6)]:
                for K, L in [(2, 2), (3, 2), (3, 3)]:
                    physical(z[row], z[row], z[row], K, L)
                    count += 1
    print("dense placements", 12, "all retained erasure labels", count)
    p = (0.14, 0.61, 0.85)
    for W in (32, 256, 2048):
        normal, reverse, disagreement = noisy(p, W, 3, 0.1, 2, 2)
        print("Fourier", W, round(normal, 9), round(reverse, 9), round(disagreement, 9))
        if W == 256:
            assert normal > 0.76 and reverse < 0.01 and disagreement > 0.01
    assert disagreement < 0.005


def harmonic():
    """Joint placement of each occurrence among the same harmonic Schmidt labels."""
    tests = 0
    for L in (5, 8, 12):
        D = 2**L - 1
        j = np.arange(1, D + 1)
        H = sum(1 / j)
        amplitudes = 1 / np.sqrt(j * H)
        level = 2.0 ** np.floor(np.log2(j))
        uniform = 1 / np.sqrt(L * level)
        filt = np.sqrt(level / j)
        success = sum((uniform * filt) ** 2)
        assert 0.5 < success <= 1 and np.allclose(
            uniform * filt / sqrt(success), amplitudes
        )
        vectors = []
        K = 7
        for k in range(1, K + 1):
            out = np.zeros(D * K)
            for occ in range(k):
                out[occ : k * D : k] = amplitudes / sqrt(k)
            vectors.append(out)
        gram = np.array(vectors) @ np.array(vectors).T
        lower = 1 - sum(1 / np.arange(1, K + 1)) / H
        assert gram.min() >= lower and np.allclose(gram.diagonal(), 1.0)
        tests += K**2
    print("common harmonic", tests, "overlaps, min at 12", round(gram.min(), 9))


def coarse():
    """Empirical list versus the actual optimum over repeated coordinates."""
    rng = np.random.default_rng(175500)
    pop = np.array([0, 0, 0, 0.5, 1 / 3, 1 / 3, 2 / 3, 2 / 3])
    target = 25 * sqrt(3) / 48
    for m in (8, 32, 64):
        results = []
        for _ in range(12):
            bag = rng.choice(pop, size=m)
            true = np.exp(2j * np.pi * bag)
            shift = rng.random()
            est = np.exp(2j * np.pi * (np.floor(bag * 128 - shift) + shift + 0.5) / 128)
            results.append(score(true, est, 65536, 8192))
        print("empirical", m, round(np.mean(results), 7), "whole", round(target, 7))


if __name__ == "__main__":
    simulate()
    two_bins()
    example()
    harmonic()
    coarse()
