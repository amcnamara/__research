"""Opposite Bell questions.  Compare cycle surgery, actual answers and a separate probe."""

from collections import Counter
from itertools import pairwise, permutations, product
from math import cos, pi, sqrt

import numpy as np
from succinct_reversible_orbits_in_a_fixed_matching_proof import (
    QuantifiedClock,
    matrix_value,
)


def truth(prefix, clauses, assignment=0, depth=0):
    if depth == len(prefix):
        return matrix_value(clauses, assignment)
    test = all if prefix[depth] == "A" else any
    return test(
        truth(prefix, clauses, assignment + (i << depth), depth + 1) for i in (0, 1)
    )


def layout(prefix, clauses):
    """Compute *one* public successor and predecessor, with no truth oracle."""
    src = QuantifiedClock(prefix, clauses)
    H = W = 1 << src.width
    T = 4 * H
    schedule = [src.gate(tick) for tick in range(H)]

    def step(u, backwards=False):
        tick, x = divmod(u, W)
        if backwards:
            tick = (tick - 1) % T
        if tick < 2 * H:
            gate = schedule[min(tick, 2 * H - 1 - tick)]
            if gate is not None:
                x = gate.apply(x)
        if tick == T - 1:
            # Enumerate even work labels, then odd.  Bit zero is the answer.
            top = (x // 2 + (-1 if backwards else 1)) % (W // 2)
            x = 2 * top + ((x & 1) ^ int(x < 2 if backwards else top == 0))
        return (tick if backwards else (tick + 1) % T) * W + x

    n = W * T
    g = np.fromiter(map(step, range(n)), int)
    inverse = np.fromiter((step(i, True) for i in range(n)), int)
    assert np.array_equal(g[inverse], np.arange(n))
    # Relocate the start name after the named midpoint.
    pre = inverse[0]
    t = H * W
    g[pre], g[t], g[0] = g[0], 0, g[t]
    a, b = (2 * H + 1) * W, 2 * H * W + 1
    assert a != b
    return g, a, b, W


def cycles(g):
    seen = set()
    for start in range(len(g)):
        if start in seen:
            continue
        x = start
        cycle = []
        while x not in seen:
            cycle.append(x)
            seen.add(x)
            x = g[x]
        assert x == start
        yield np.array(cycle)


def probes(n):
    i = np.arange(n)
    W = int(sqrt(n // 4))
    assert 4 * W * W == n
    idle = (i >= n // 2) * (1 - 2 * ((i // W) % 2)) * sqrt(2 / n)
    return np.ones(n) / sqrt(n), idle, idle * (1 - 2 * (i % 2))


def readout(g, a, b, W, q):
    (order,) = cycles(g)
    n = len(g)
    phase = np.empty(n, dtype=int)
    phase[order] = np.arange(n)
    assert (phase[b] - phase[a]) % n == n // 2 - 1 + q
    cut = g.copy()
    cut[a], cut[b] = g[b], g[a]
    lengths = sorted(map(len, cycles(cut)))
    assert lengths == [n // 2 - 1 + q, n // 2 + 1 - q]
    ideal = 1 - 2 * (phase % 2)
    cheap = 1 - 2 * ((np.arange(n) // W) % 2)
    assert np.all(ideal[g] == -ideal)
    assert sum(cheap[g] == cheap) == 2
    u, *p = probes(n)
    for i, z in enumerate(p):
        assert abs(z @ u) < 1e-10 and abs(z @ z - 1) < 1e-10
        # Four Fourier modes can erase both probes.  W must exceed two.
        assert abs(2 * abs(z @ (ideal * u)) ** 2 - (q == i)) < 1e-9
        shifted = ideal * u * np.exp(4j * pi * phase / n)
        assert abs(z @ shifted) < 1e-9
        assert abs(2 * abs(z @ (cheap * u)) ** 2 - (i == 0)) < 1e-9
    return order


def hermitian(rng, n):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    v = np.linalg.qr(z)[0]
    return (v * (1 - 2 * rng.integers(2, size=n))) @ v.conj().T


def fourier(order):
    n = len(order)
    v = np.empty((n, n), dtype=complex)
    v[order] = np.exp(2j * pi * np.outer(np.arange(n), np.arange(n)) / n) / sqrt(n)
    return v


def physical(g, order, q):
    """Real question states and control on actual physical coordinates."""
    n = len(g)
    h = n // 2
    perm = np.eye(n)[g]
    basis = fourier(order)
    u, *p = probes(n)
    I = np.eye(n)
    for move in (False, True):
        permute = (np.arange(n) + h) % n
        if move:
            permute[[0, 2, h, h + 2]] = permute[[2, 0, h + 2, h]]
        A = basis[:, permute] @ basis.conj().T
        B = A.conj()
        assert np.allclose(A.conj().T, A) and np.allclose(A @ A, I)

        def corr(state, A=A, B=B):
            return np.vdot(state, A @ state @ B.T).real

        first = corr(I / sqrt(n))
        second = corr(perm.T / sqrt(n))
        beta = (first - second) / 2
        assert abs(first - 1) < 1e-10
        assert abs(beta - (1 - 2 * move * (1 - cos(4 * pi / n)) / n)) < 1e-10
        for i, z in enumerate(p):
            plus, minus = (
                corr((np.outer(u, u) + sign * np.outer(z, z)) / sqrt(2))
                for sign in (1, -1)
            )
            assert abs(plus - minus - ((i == q) and not move)) < 1e-10
        print(
            "truth",
            q,
            "shift",
            int(move),
            "N",
            n,
            "bias",
            f"{beta:.12f}",
            "last probe",
            round(plus - minus, 9),
        )


def quantify():
    signs = Counter()
    for d in range(1, 4):
        for prefix in map("".join, product("AE", repeat=d)):
            for terms in product((-1, 1), repeat=d):
                # A chain of implications and a final literal.
                lit = [(j + 1) * s for j, s in enumerate(terms)]
                clauses = [(x, -y) for x, y in pairwise(lit)] + [(lit[-1],)]
                q = int(truth(prefix, clauses))
                g, a, b, W = layout(prefix, clauses)
                order = readout(g, a, b, W, q)
                if signs[q] == 0:
                    physical(g, order, q)
                signs[q] += 1
    assert sum(signs.values()) == 84
    print("clean clocks", sorted(signs.items()), "through", len(g))


def dual_cycles(shape):
    n = sum(shape)
    k = sum(i % 2 for i in shape)
    z = np.concatenate([np.exp(2j * pi * np.arange(m) / m) for m in shape])
    t = np.ones(n)
    if k:
        a = 1 - 1 / (2 * n * n)
        t[np.isclose(z, 1)] = a
        t[np.isclose(z, -1)] = 1 / a
        assert t.mean() <= 1 - 1 / (4 * n**3)
    assert np.all(abs(z[:, None] - z[None, :]) ** 2 <= 4 * np.outer(t, t) + 1e-12)
    return z, t


def small():
    census = Counter()
    for n in (2, 4, 6, 8):
        for g in permutations(range(n)):
            if any(i == v for i, v in enumerate(g)):
                continue
            shape = tuple(sorted(map(len, cycles(g))))
            census[shape] += 1
            if all(m % 2 == 0 for m in shape):
                h = np.zeros(n, dtype=int)
                for c in cycles(g):
                    h[c] = 1 - 2 * (np.arange(len(c)) % 2)
                assert np.all(h[list(g)] == -h)
    for shape in census:
        dual_cycles(shape)
    print(
        "derangements",
        census.total(),
        "shapes",
        len(census),
        "perfect",
        sum(count for shape, count in census.items() if all(m % 2 == 0 for m in shape)),
    )


def shared():
    # In matching eigenbases let M_ij be the prior sandwich of
    # A_ij (on Alice's prior register) tensor B_ij (on Bob's).
    # Sum with no conjugation on B, including when it has complex entries.
    def compress(A, B, p, n):
        root = np.sqrt(p)
        r = len(root)
        return np.einsum(
            "a,b,iajb,iajb->ij",
            root,
            root,
            A.reshape(n, r, n, r),
            B.reshape(n, r, n, r),
        )

    swap = np.eye(4)[[0, 2, 1, 3]]
    M = compress(swap, swap, [0.8, 0.2], 2)
    assert abs(abs(M[0]).sum() - 1.2) < 1e-12 and abs(M).sum() < 2
    print("SWAP", M.tolist(), "row", abs(M[0]).sum())
    rng = np.random.default_rng(1741)
    count = 0
    for n, shape in ((2, (2,)), (4, (4,)), (8, (8,)), (8, (3, 3, 2)), (8, (3, 5))):
        z, t = dual_cycles(shape)
        for r in (1, 2, 3, 5):
            for _ in range(8):
                p = rng.dirichlet(0.25 * np.ones(r))
                A, B = (hermitian(rng, r * n) for _ in range(2))
                M = compress(A, B, p, n)
                assert abs(M).sum() <= n + 1e-10
                sums = []
                for lam in (np.ones(n), z):
                    state = np.diag(np.kron(lam, np.sqrt(p))) / sqrt(n)
                    sums.append(np.vdot(state, A @ state @ B.T).real)
                    assert abs(sums[-1] - np.vdot(lam, M @ lam).real / n) < 1e-9
                score = (sums[0] - sums[1]) / 2
                assert score <= t.mean() + 1e-10
                if len(shape) == 1:
                    for i in range(n):
                        x = M[(i + n // 2) % n, i].real
                        assert (1 - x) * (1 - cos(pi / n)) <= n * (1 - score) + 1e-10
                count += 1
    print("prior tests", count)


if __name__ == "__main__":
    small()
    shared()
    quantify()
