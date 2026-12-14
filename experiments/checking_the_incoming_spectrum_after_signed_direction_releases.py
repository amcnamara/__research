"""Test the incoming state of a directional walk, including all even-flip sectors."""

from itertools import combinations, product
from math import acos, asin, sin, sqrt

import numpy as np

HOT, COLD = (3124503 / 134217728, 780069 / 33554432)


def one(r, w):
    # Direct physical-site heat bath, signs gauged to even parity.
    x = np.arange(2**r)
    parity = np.array([i.bit_count() % 2 for i in range(len(x))])
    m = w**parity
    H = np.zeros((len(x), len(x)))
    for i in range(r):
        y = x ^ (1 << i)
        d = m[y] / (m + m[y])
        H[x, x] += d
        H[x, y] = -np.sqrt(d * d[y])
    basis = []
    for z in range(2 ** (r - 1)):
        signs = np.array([(-1.0) ** ((z & n).bit_count()) for n in range(2**r)])
        basis.extend(signs * (parity == j) * 2 ** ((1 - r) / 2) for j in (0, 1))
    V = np.array(basis)
    energy = V @ H @ V.T
    for z in range(2 ** (r - 1)):
        j = 2 * z
        t = -(r - 2 * z.bit_count()) * sqrt(w) / (1 + w)
        assert abs(energy[j, j + 1] - t) < 1e-12
    sectors = np.array(
        [np.linalg.eigvalsh(energy[j : j + 2, j : j + 2]) for j in range(0, 2**r, 2)]
    )
    assert np.max(abs(np.sort(sectors.ravel()) - np.linalg.eigvalsh(H))) < 1e-11
    psi = np.sqrt(HOT**parity) * np.exp(1j * np.pi / 4 * parity)
    psi /= np.linalg.norm(psi)
    pm = np.diag(V @ np.diag(abs(psi) ** 2) @ V.T).reshape(-1, 2).sum(axis=1)
    assert abs(pm - 1 / len(pm)).max() < 1e-11
    assert np.linalg.norm((V @ psi)[2:]) < 1e-11
    print(
        "r,weight,levels,least nontrivial,initial dephased plane mass",
        r,
        w,
        len(set(sectors.round(7).ravel())),
        sectors[1:, 0].min(),
        pm[0],
    )


def thresholds():
    z = np.array([1.0, np.exp(1j * np.pi / 4) * sqrt(HOT)]) / sqrt(1 + HOT)
    axes = [np.array([1.0, sqrt(w)]) / sqrt(1 + w) for w in (HOT, COLD)]
    sep = asin(abs(np.linalg.det(axes)))
    for g in axes:
        a = asin(abs(np.linalg.det([g, z])))
        print("incoming", a / sep, a - 1133 * sep, a - 1134 * sep)
        assert a - 1133 * sep > 1.875e-5 and a - 1134 * sep < -4.5e-5
    assert min(236 * w / (60 * (1 + w) ** 2) for w in (HOT, COLD)) > 0.087


def kron(items):
    r = np.array([[1.0]])
    for a in items:
        r = np.kron(r, a)
    return r


def parity_H(w):
    e = np.array([sqrt(w), -1.0])
    return 60 * np.outer(e, e) / (1 + w)


def place(n, targets):
    return kron(targets.get(i, np.eye(2)) for i in range(n))


def factors(n, w, t, marked=None):
    # Direction on a single named site of star 0.
    d = place(n, {0: np.diag([sqrt(w), 1.0]) / sqrt(120 * n * (1 + w))})
    x = place(n, {0: np.array([[0.0, 1.0], [1.0, 0.0]])})
    H = [place(n, {j: parity_H(w)}) for j in range(n)]
    u = sum(H) / (60 * n)
    I = np.eye(1 << n)

    def direct(k):
        a, b = 0 * I, I
        for _ in range(abs(k)):
            a, b = b, (2 * I - u) @ b - a
        return a if k > 0 else -a

    if marked is None:
        return d @ direct(1 - t) + x @ d @ direct(t)
    if t == -1:
        # One touched-site monomial of the removed prefix.
        return (2 * d - x @ d) if marked == -1 else -d @ H[marked] / (60 * n)
    touched = {0, marked} if marked >= 0 else {0}
    m = n - len(touched)
    roots = np.exp(2j * np.pi * np.arange(m + 1) / (m + 1))

    def coeff(j, k):
        if not j:
            return k
        alpha = acos(1 - j / (2 * n))
        return sin(k * alpha) / sin(alpha)

    g = np.array([1.0, sqrt(w)]) / sqrt(1 + w)
    good = np.outer(g, g)
    bad = np.eye(2) - good

    def lift(k):
        out = I * 0j
        for bits in product([0, 1], repeat=len(touched)):
            ys = np.array([coeff(j + sum(bits), k) for j in range(m + 1)])
            # Interpolate independently at each outside eigenvalue.
            z = np.linalg.solve(np.array([roots**j for j in range(m + 1)]), ys)
            assert max(abs(z)) <= abs(k) + 1e-10
            op = {i: [good, bad][b] for i, b in zip(sorted(touched), bits)}
            for r, c in zip(roots, z):
                out += c * kron(op.get(j, good + r * bad) for j in range(n))
        return out

    return d @ lift(1 - t) + x @ d @ lift(t)


def signed_prefix():
    n = 5
    z = np.array([1.0, np.exp(1j * np.pi / 4) * sqrt(HOT)]) / sqrt(1 + HOT)
    start = kron([z] * n).ravel()
    for w, v in [(HOT, COLD), (COLD, HOT)]:
        schedule = [(w, 4), (v, -1), (w, 0), (w, -3)]

        def run(marked=None, schedule=schedule):
            out = start
            for weight, t in schedule:
                out = factors(n, weight, t, marked) @ out
            return out

        terms = [run(j) for j in range(-1, n)]
        full = run()
        assert np.linalg.norm(full - sum(terms)) < 1e-16
        assert np.linalg.norm(full - terms[0]) > 1e-12
        g = np.array([1.0, sqrt(v)]) / sqrt(1 + v)
        # Incoming test has a different weight from the final retained pulse.
        ground = kron([g] * n).ravel()
        p = abs(ground @ full) ** 2
        print(
            "hot first",
            w == HOT,
            "opposite test",
            p,
            "sum of separate masses",
            sum(abs(ground @ t) ** 2 for t in terms),
        )
        assert abs(p - sum(abs(ground @ t) ** 2 for t in terms)) > p / 100


def load(masks, n, w, t, unload, signs=0):
    x = np.arange(1 << n)
    E = np.array(
        [sum(((int(i) & m).bit_count() ^ (signs >> j)) & 1 for j, m in enumerate(masks)) for i in x]
    )
    mass = w**E
    partner = np.array([x] + [x ^ (1 << j) for j in range(n)])
    p = mass[partner] / (mass + mass[partner]) / (2 * n)
    p[0] = 1 - p[1:].sum(axis=0)
    D = np.sqrt(p)
    isometry = D[:, :, None] * np.eye(len(x))[None, :, :]

    def reflect(V, F):
        return 2 * V[:, :, None] * np.einsum("bi,bij->ij", V, F) - F

    def swap(F):
        return F[np.arange(n + 1)[:, None], partner]

    K = isometry
    for _ in range(abs(t)):
        K = swap(reflect(D, K)) if t > 0 else reflect(D, swap(K))
    if unload:
        u = D.copy()
        u[0] += 1
        K = reflect(u / np.linalg.norm(u, axis=0), K)
    assert np.max(abs(sum(k.T @ k for k in K) - np.eye(len(x)))) < 1e-12
    return K, E, 2 * n * (np.eye(len(x)) - sum(j.T @ k for j, k in zip(isometry, swap(isometry))))


def joint(masks, n, shifts):
    x = np.arange(1 << n)
    flips = [np.eye(len(x))[x ^ s] for s in shifts]
    sectors = []
    for bits in product([1, -1], repeat=len(flips)):
        p = np.eye(len(x))
        for U, bit in zip(flips, bits):
            p = p @ (np.eye(len(x)) + bit * U) / 2
        sectors.append(p)

    def sector_mass(rho):
        return np.array([np.trace(P @ rho) for P in sectors])

    K, E, _ = load(masks, n, HOT, 1, False)
    rho = np.diag(HOT**E)
    rho /= np.trace(rho)
    assert np.max(abs(sector_mass(rho) - 1 / len(sectors))) < 1e-12
    # Interfere the two flip labels of the first region. A single outcome
    # can select one sign exactly, unlike the sum of all outcomes.
    K[1], K[2] = (K[1] + K[2]) / sqrt(2.0), (K[1] - K[2]) / sqrt(2.0)
    combined = rho * 0
    for i, k in enumerate(K):
        r = k @ rho @ k.T
        if i in (1, 2):
            sign = 1 if i == 1 else -1
            assert np.trace(r) > 1e-6 and abs(np.trace(flips[0] @ r) / np.trace(r) - sign) < 1e-12
        t = [0, -3, 2][i % 3]
        J, _, _ = load(masks, n, COLD if i % 2 else HOT, t, i % 2 == 0)
        for v in J:
            assert all(np.max(abs(u @ v - v @ u)) < 1e-12 for u in flips)
        updated = sum(j @ r @ j.T for j in J)
        assert np.max(abs(sector_mass(updated) - sector_mass(r))) < 1e-12
        combined += updated
    assert np.max(abs(sector_mass(combined) - sector_mass(rho))) < 1e-12
    print("masks, surviving joint sector weights", masks, sector_mass(combined))


def no_isolated_check():
    # Make each of the four vertex parities a signed equation on incident
    # edges. A triangle is an even translation of the resulting system.
    edges = list(combinations(range(4), 2))
    stars = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(4)]
    triangles = [63 ^ s for s in stars]
    x = np.arange(64)
    I = np.eye(64)
    odd = [(I - I[x ^ s]) / 2 for s in triangles]
    assert len({tuple((s >> i) & 1 for s in stars) for i in range(6)}) == 6
    for signs, w in product(range(16), (HOT, COLD)):
        K, E, H = load(stars, 6, w, -3, True, signs)
        terms = []
        r = w**E
        for i in range(6):
            Y = x ^ (1 << i)
            p = r[Y] / (r + r[Y])
            T = np.diag(p)
            T[x, Y] = -np.sqrt(p * p[Y])
            terms.append(T)
        assert np.max(abs(H - sum(terms))) < 1e-12
        for s, O in zip(triangles, odd):
            assert all(np.max(abs(j @ O - O @ j)) < 1e-12 for j in K)
            local = sum(terms[i] for i in range(6) if (s >> i) & 1)
            assert min(np.linalg.eigvalsh(local - w**3 * O)) > -1e-11
        # Each edge is used in two of the four triangles.
        assert min(np.linalg.eigvalsh(H - w**3 * sum(odd) / 2)) > -1e-11
    counts = [sum((i & s).bit_count() % 2 for s in triangles) for i in x]
    assert [counts.count(i) for i in range(5)] == [8, 0, 48, 0, 8]
    print("dependent triangle shifts", [counts.count(i) for i in range(5)])


if __name__ == "__main__":
    no_isolated_check()
    thresholds()
    signed_prefix()
    joint([3, 28], 5, [3, 12, 20])
    joint([7, 28], 5, [3, 24])
    for w in (HOT, COLD):
        for r in (2, 3, 5, 8):
            one(r, w)
