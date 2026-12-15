"""Check the price reduction and the number of power traces needed.

Run with NumPy and SciPy. The circuits below retain the entire data register.
They never supply an eigenbasis or pure work qubits as part of the instance.
"""

from fractions import Fraction as Q
from math import comb, cos, lcm, pi, sqrt

import numpy as np
from scipy.linalg import block_diag
from scipy.optimize import linear_sum_assignment

RNG = np.random.default_rng(1764)
S = 80 / 1601
C = 1599 / 1601
B = sqrt(3) / 2
R = np.array([[C, -S], [S, C]])
OMEGA = np.exp(2j * pi / 3)
SHIFT = np.roll(np.eye(3), 1, axis=0)


def near(x, y, eps=2e-9):
    np.testing.assert_allclose(x, y, atol=eps, rtol=0)


def chord(z):
    return abs(z[:, None] - z[None, :]) / 2


def flat(z):
    d = chord(z)
    i, j = linear_sum_assignment(-d)
    return d[i, j].mean()


def game(v, power):
    """The actual 16N by 16N relative unitary."""
    n = len(v)
    ident = np.eye(n)
    d = block_diag(v, ident)
    r = np.kron(R, ident)
    w = r @ d @ r @ d.conj().T
    leaf = np.linalg.matrix_power(w, power)
    tw = np.eye(2 * n)
    return block_diag(np.kron(SHIFT, tw), -np.kron(SHIFT, leaf), 1j * tw, -1j * tw)


def phase_case(v, power):
    n = len(v)
    g = game(v, power)
    near(g.conj().T @ g, np.eye(16 * n))
    near(g.trace(), 0)
    theta = np.arccos(np.clip(C * C - S * S * np.linalg.eigvals(v).real, -1, 1))
    phases = np.exp(1j * power * np.r_[theta, -theta])
    core = np.repeat(OMEGA ** np.arange(3), 2 * n)
    z = np.r_[core, -core * np.tile(phases, 3), np.full(2 * n, 1j), np.full(2 * n, -1j)]
    err = abs(z[:, None] - np.linalg.eigvals(g)[None, :])
    i, j = linear_sum_assignment(err)
    assert err[i, j].max() < 1e-7
    assert err.shape == g.shape
    a = 6 * n
    d = chord(z)
    f = d[np.arange(a), np.arange(a, 2 * a)]
    t = np.sqrt(np.mean(f * f))
    u = np.r_[np.full(a, t), f * f / t, np.ones(4 * n)]
    w = np.r_[np.ones(a), 2 * f - 1, np.ones(4 * n)]
    assert min(min(w), min(u)) > 0.989
    assert np.min(np.outer(u, u) - d * d) > -1e-10
    assert np.min((w[:, None] + w[None, :]) / 2 - d) > -1e-10
    # Certify the symmetric tight-edge weights on every block.
    dual = np.zeros_like(d)
    for start in range(0, a, 2 * n):
        dual[start : start + 2 * n, a + start : a + start + 2 * n] = u[
            a + start : a + start + 2 * n
        ] / (2 * n)
    dual[2 * a : 2 * a + 2 * n, -2 * n :] = 1 / (2 * n)
    dual += dual.T
    near(dual.sum(axis=1), u)
    prob = dual / u[:, None]
    near((np.sqrt(prob * prob.T) * d).sum() / len(z), u.mean())
    near(flat(z), w.mean())
    cos_mean = (
        2 * ((4 * u.mean() - 1) / 3) ** 2 - 1 if power == 1 else (4 * w.mean() - 1) / 3
    )
    recovered = (1 - cos_mean) / (S * S) - 1
    near(recovered, v.trace().real / n)
    return abs(recovered - v.trace().real / n), u.mean(), w.mean()


def gates():
    stats = []
    for n in [1, 2, 4, 8, 16]:
        v0 = np.eye(n)
        registers = [v0, -v0, 1j * v0, np.roll(v0, 1, axis=0)]
        registers.append(np.diag(np.resize([1.0, -1.0], n)))
        for _ in range(3):
            v, _ = np.linalg.qr(RNG.normal(size=(n, n)) + 1j * RNG.normal(size=(n, n)))
            registers.extend([v, -1j * v])
        for v in registers:
            for power in [1, 2]:
                stats.append(phase_case(v, power))
    print("full games", len(stats), "max trace error", max(t[0] for t in stats))
    for mode in [1, 2]:
        print(
            "balanced reflection, power", mode, phase_case(np.diag([1.0, -1.0]), mode)
        )


def kernel():
    """Adversarial phase lists. Rebuild a nonnegative law just from moments."""
    checks = 0
    for n in [1, 2, 7, 19]:
        for x in [
            np.zeros(n),
            np.arange(n) / n,
            RNG.random(n),
            np.full(n, 0.5 - 2**-21),
        ]:
            z = np.exp(2j * pi * x)
            for r in [2, 3, 8, 31, 64, 129]:
                count = 2 * r
                grid = np.exp(2j * pi * np.arange(count) / count)
                rel = z[:, None] * grid[None, :].conj()
                series = sum(rel**k for k in range(r))
                norm = (2 * r**3 + r) / 3
                q = abs(series) ** 4 / (norm * count)
                near(q.sum(axis=1), np.ones(n))
                near((q * abs(1 - rel) ** 2).sum(axis=1), np.full(n, 2 * r / norm))
                triangle = r - abs(np.arange(1 - r, r))
                coeff = np.convolve(triangle, triangle)

                def recover(
                    e, count=count, r=r, z=z, coeff=coeff, norm=norm, grid=grid
                ):
                    ans = np.ones(count)
                    for k in range(1, 2 * r - 1):
                        est = np.mean(z**k) + e * np.exp(1j * k * k)
                        ans += (
                            2 * coeff[2 * r - 2 + k] / norm * (est * grid ** (-k)).real
                        )
                    return ans / count

                near(recover(0), q.mean(axis=0))
                e = 1 / (100 * count**3)
                p = np.maximum(recover(e), 0)
                p /= p.sum()
                assert np.linalg.norm(p - q.mean(axis=0), ord=1) <= 4 * count * e
                checks += 1
    print("grids with and without hostile trace errors", checks)


def check_moments(m):
    """All moment equalities use integers or fractions, no numerical null space."""
    jj = [Q(0), Q(1, 2), *map(Q, range(1, m + 1))]
    w = [Q(-1), Q(0)] + [
        Q((-1) ** j * 2 * comb(2 * m, m + j), (4 * j * j - 1) * comb(2 * m, m))
        for j in range(1, m + 1)
    ]
    w[1] = -sum(w)
    scale = lcm(*(q.denominator for q in w))
    v = [int(q * scale) for q in w]
    lifted = [int(2 * q) for q in jj]
    powers = [1] * len(jj)
    for _ in range(m + 1):
        assert sum(r * b for r, b in zip(v, powers)) == 0
        powers = [b * j * j for b, j in zip(powers, lifted)]
    assert sum(r * b for r, b in zip(v, powers)) != 0
    mass = sum(r for r in v if r > 0)
    assert scale <= mass <= 2 * scale
    assert sum(j * r for j, r in zip(jj, v)) >= Q(mass, 12)
    for sign in [-1, 1]:
        assert sum(j * j * max(sign * r, 0) for j, r in zip(jj, v)) <= 2 * m * mass
    n = 1 << max((12 * mass - 1).bit_length(), (2**20 * m - 1).bit_length())
    mult = n // (6 * mass)
    core = mult * mass * 6
    # Fill in common triples of ± directions before the last even remainder.
    common = (n - core) // 6
    rest = n - core - 6 * common
    assert core * 2 >= n and rest in (2, 4)
    # Keep the eigenvalues compressed. Check the actual half-chords and prices.
    y = np.array([float(j / (1000 * m)) for j in jj])
    t = 2 * np.arcsin(y)
    target = np.sin(pi / 3 + t)
    x = np.tile(np.r_[t, -t], 3) + np.repeat(np.arange(3) * 2 * pi / 3, 2 * len(t))
    z = np.r_[np.exp(1j * x), 1j, -1j]
    price = np.r_[np.tile(target + 2 * y * y, 6), 2, 2]
    assert np.min(np.outer(price, price) - chord(z) ** 2) > -1e-10

    def score(sign, h):
        probs = np.array([max(r * sign, 0) * 6 * mult / n for r in v])
        probs[0] += 6 * common / n
        return probs @ (target + h * 2 * y * y) + (1 + h) * rest / n

    gap = score(1, 0) - score(-1, 1)
    assert m * gap > 1 / 50000
    return n.bit_length() - 1, m * gap


def differences():
    orders = [*range(1, 41), 64, 96, 128, 192, 256, 512]
    obs = [check_moments(m) for m in orders]
    print(
        "matched power lists",
        len(obs),
        "min certified scaled gap",
        min(g for _, g in obs),
    )
    for m, o in zip(orders, obs):
        if m in [1, 4, 32, 128, 512]:
            print("power cutoff", m, "log2 dimension", o[0], "scaled gap", o[1])


def block_permutations():
    # For each honest random seed, one block is permanent. Select the second one.
    count = 0
    for k in [1, 2, 4, 8, 16]:
        for accept in range(k + 1):
            vals = []
            for x in range(k):
                for fixed in [True, False]:
                    vals.extend(
                        [1, -1, 1, OMEGA, OMEGA**2, 1, OMEGA, OMEGA**2]
                        if fixed or x < accept
                        else [1, -1] * 4
                    )
            z = np.array(vals)
            p = (1 + accept / k) / 2
            a, b, c = (4 - p) / 8, (4 - 3 * p) / 8, p / 4
            h = (a * B - b / B) / 2
            assert 0 <= h <= c * B
            near(flat(z), 2 * b + (1 - 2 * b) * B)
            prices = np.where(abs(z + 1) < 0.01, 1 / B, B)
            assert (prices[:, None] * prices[None, :] - chord(z) ** 2).min() > -1e-10
            near(prices.mean(), (1 - b) * B + b / B)
            near(2 * (b / B + 2 * h + c * B - h), prices.mean())
            near(z.sum(), 0)
            count += 1
    print("permutation block tests", count)


def cycle_obstructions():
    worst = 100
    for m in range(1, 1001):
        odd = m + 1 + m % 2
        assert odd > m and odd % 2
        n = 1 << (64 * odd**3 - 1).bit_length()
        r = n % (2 * odd)
        price = cos(pi / (2 * odd))
        other = cos(pi / (2 * (odd + 1)))
        # Both are derangements, with no cycles detectable up to m.
        if 0 < r <= m:
            r += 2 * odd
        assert r == 0 or (r % 2 == 0 and r > m)
        assert other > price
        cheap = ((n - r) / n) * price + (r / n) / price
        worst = min(worst, (1 - cheap) * m * m)
        assert cheap < 1 - 1 / (30 * m * m)
    print("permutation power cutoffs", m, "min scaled gap", worst)


if __name__ == "__main__":
    gates()
    kernel()
    differences()
    block_permutations()
    cycle_obstructions()
