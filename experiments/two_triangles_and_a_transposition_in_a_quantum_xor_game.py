"""Check an XOR score with two Bell questions at every prior rank on a short grid.

Requires NumPy and SciPy. Run from the root with
uv run --no-project --with scipy python -B experiments/two_triangles_and_a_transposition_in_a_quantum_xor_game.py
"""

from itertools import permutations
from math import sqrt

import numpy as np
from scipy.optimize import linear_sum_assignment

B = sqrt(3) / 2
LIMIT = (7 * B + 1 / B) / 8
F = np.array([1, 2, 0, 4, 5, 3, 7, 6])
OMEGA = np.exp(2j * np.pi / 3)
Z = np.array([1, 1, 1, -1, OMEGA, OMEGA, OMEGA.conjugate(), OMEGA.conjugate()])
PRICE = np.array([B] * 3 + [1 / B] + [B] * 4)
CHORD = (1 - Z.conj()[:, None] * Z[None, :]) / 2
assert np.all(np.abs(CHORD) ** 2 <= np.outer(PRICE, PRICE) + 1e-14)


def singular(d):
    """Positive top singular vectors of (I-bR)^-1."""
    R = np.eye(d)[np.arange(d) // 3]
    L = np.eye(d) - B * R
    _, s, V = np.linalg.svd(L)
    u = np.sign(V[-1, 0]) * V[-1]
    assert np.all(u > 0) and np.allclose(u, np.sort(u)[::-1])
    assert np.min(L @ u) > -1e-12
    return u, LIMIT - s[-1] ** 2 / (8 * B)


def strategy(u):
    """Use each negative slot once. Pair the leftover cube roots explicitly."""
    mate = {}
    d = len(u)

    def edge(x, y):
        assert x != y and x not in mate and y not in mate
        mate[x], mate[y] = y, x

    for i in range(d):
        edge((3, i), (i % 3, i // 3))
    deferred = None
    for i in range(d):
        left = [(c, i) for c in range(3) if (c, i) not in mate]
        high = [(4, i), (5, i)]
        low = [(6, i), (7, i)]
        if len(left) >= 2:
            edge(left.pop(), high.pop())
            edge(left.pop(), low.pop())
        if left:
            if deferred is None:
                edge(left.pop(), low.pop())
                deferred = high.pop()
            else:
                edge(left.pop(), high.pop())
                edge(deferred, low.pop())
                deferred = None
        for plus, minus in zip(high, low, strict=True):
            edge(plus, minus)
    assert deferred is None and len(mate) == 8 * d
    cost = sum(u[i] * u[j] * abs(CHORD[a, b]) for (a, i), (b, j) in mate.items()) / 8
    return mate, cost


def physical(u, mate):
    """Dense test of *both* sign expectations on actual question bases."""
    d = len(u)
    E = np.zeros((8, 8), complex)
    for j, ids in enumerate(
        [
            [0, 1, 2],
            [3, 4, 5],
            [6, 7],
            [6, 7],
            [0, 1, 2],
            [3, 4, 5],
            [0, 1, 2],
            [3, 4, 5],
        ]
    ):
        E[ids, j] = Z[j] ** (-np.arange(len(ids))) / sqrt(len(ids))
    I = np.eye(8)
    P = I[:, F]
    assert np.allclose(E.conj().T @ E, I) and np.allclose(P @ E, E * Z)
    X = np.zeros((8 * d, 8 * d), complex)
    Y = np.zeros_like(X)
    for (a, i), (b, j) in mate.items():
        c = CHORD[a, b]
        X[a * d + i, b * d + j] = np.conj(c) / abs(c)
        Y[a * d + i, b * d + j] = 1
    basis = np.kron(E, np.eye(d))
    A = basis @ X @ basis.conj().T
    D = basis.conj() @ Y @ basis.T
    for op in (A, D):
        assert np.allclose(op.conj().T, op)
        assert np.allclose(op @ op, np.eye(8 * d))

    def corr(T):
        psi = np.kron(T / sqrt(8), np.diag(u))
        return np.vdot(psi, A @ psi @ D.T).real

    return corr(I), corr(P)


def assignment(u):
    C = np.kron(abs(CHORD), np.outer(u, u))
    ii, jj = linear_sum_assignment(C, maximize=True)
    return C[ii, jj].sum() / 8


def check():
    flat = max(np.mean(abs(CHORD[np.arange(8), p])) for p in permutations(range(8)))
    assert np.isclose(flat, (1 + 3 * B) / 4)
    print("flat", flat, "limit", LIMIT)
    rng = np.random.default_rng(1746)
    draws = 0
    for d in [*range(1, 35), 81, 243, 729]:
        u, upper = singular(d)
        mate, value = strategy(u)
        assert value <= upper + 1e-11
        assert value >= upper - 3 * B / (8 * d) - 1e-11
        if d <= 34 or d == 81:
            best = assignment(u)
            assert value <= best + 1e-11 and best <= upper + 1e-11
            for _ in range(10):
                t = np.sqrt(rng.dirichlet(rng.choice([0.2, 1.0, 4.0]) * np.ones(d)))
                t = np.sort(t)[::-1]
                e = np.maximum(0, t - B * t[np.arange(d) // 3])
                val = assignment(t)
                assert val <= LIMIT - (e @ e) / (8 * B) + 1e-11 <= upper + 2e-11
                draws += 1
        if d in (1, 2, 3, 4, 7, 9, 11, 26, 27):
            a, b = physical(u, mate)
            assert abs((a - b) / 2 - value) < 1e-11
            print("dense", d, round(a, 10), round(b, 10), round(value, 10))
        if d in (1, 3, 9, 27, 81, 243, 729):
            assert abs(upper - value) < 1e-11
            m = round(np.log(d) / np.log(3))
            print("tree", m, d, value, (LIMIT - value) * (9 / 4) ** m)
    print("independent assignments", draws)


def common_prior():
    """Independent spectra, including isolated prices, nonreal phases and loops."""
    rng = np.random.default_rng(880)
    trials = 0
    for n in range(2, 9):
        for k in range(4):
            edges = rng.integers(0, 7, size=(n, n))
            if k == 0:
                edges[1:, 1:] = 0
                edges[0, 1:] += 1
            if k == 1:
                edges[-1, :] = 0
                edges[:, -1] = 0
            if k == 2:
                np.fill_diagonal(edges, 0)
            m = edges + edges.T
            if not np.any(m):
                m[0, 0] = 1
            t = m.sum(axis=1)
            phases = rng.normal(size=(n, n))
            coeff = np.sqrt(np.outer(t, t)) * np.exp(1j * (phases - phases.T))
            coeff[m == 0] *= 0.65
            norm = sum(abs(np.linalg.eigvalsh(coeff)))
            coeff /= norm
            exact = t.sum() / norm
            assert np.allclose(coeff, coeff.conj().T) and exact <= 1 + 1e-12
            losses = []
            for d in (16, 256, 4096, 65536):
                p = 1 / np.arange(1, d + 1)
                p /= p.sum()
                lanes = {}
                for i, row in enumerate(m):
                    if not t[i]:
                        continue
                    colors = np.resize(np.repeat(np.arange(n), row), d)
                    for j in np.flatnonzero(row):
                        lanes[i, j] = np.flatnonzero(colors == j)
                payoff = 0.0
                for (i, j), a in lanes.items():
                    b = lanes[j, i]
                    q = min(len(a), len(b))
                    if not q:
                        continue
                    ph = coeff[i, j].conjugate() / abs(coeff[i, j])
                    payoff += (ph * coeff[i, j]).real * np.sum(
                        np.sqrt(p[a[:q]] * p[b[:q]])
                    )
                assert payoff <= exact + 1e-10
                losses.append(exact - payoff)
            assert losses[-1] <= losses[0] + 1e-10
            trials += 1
    print("common harmonic prior", trials, "games at four ranks")


if __name__ == "__main__":
    check()
    common_prior()
