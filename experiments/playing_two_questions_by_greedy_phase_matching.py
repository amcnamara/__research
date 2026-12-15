"""Fixed directions, a log determinant, and two local Bell observables.

No prior is used when playing. The dense oracle below evaluates how the
offline routine behaves at small sizes, including all unassigned mass.
"""

from math import pi

import numpy as np

rng = np.random.default_rng(1771)


def near(a, b, tol=2e-8):
    np.testing.assert_allclose(a, b, atol=tol, rtol=0)


def adj(x):
    return x.swapaxes(-1, -2).conj()


def basis(n):
    return np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]


def had(n):
    return np.array(
        [[1 - 2 * ((a & b).bit_count() % 2) for a in range(n)] for b in range(n)]
    )


def paulis(n):
    return np.array(
        [np.eye(n)[:, np.arange(n) ^ a] * z for a in range(n) for z in had(n)]
    )


def one_direction():
    # Coordinate projections can make an individual random Pauli very bad.
    n = 64
    cuts = [10, 41, 57]
    group = np.searchsorted(cuts, np.arange(n), side="right")
    mask = group[:, None] == group[None, :]
    for k in [1, 4, 32, 512]:
        for kind in ["coordinate", "dense"]:
            u = np.eye(n) if kind == "coordinate" else basis(n)
            records = []
            for _ in range(32):
                v = np.zeros((n, n), complex)
                idx = np.arange(n)
                for _ in range(k):
                    a, b = rng.integers(n, size=2)
                    z = 1j ** rng.integers(4) * np.array(
                        [(-1.0) ** int(j & b).bit_count() for j in idx]
                    )
                    v[idx ^ a, idx] += z / np.sqrt(k)
                sv = np.linalg.svd((v @ u) * mask, compute_uv=False)
                records.append(
                    [np.count_nonzero(sv < 1e-9), np.mean(0.0001 / (0.0001 + sv**2))]
                )
            print("unoptimized", kind, k, np.mean(records, axis=0))


def logvalue(t):
    return np.linalg.slogdet(np.eye(t.shape[-1]) + adj(t) @ t)[1] / t.shape[-1]


def curvature(t, directions, p, q):
    """In the input eigenbasis, row and column group projections are diagonal."""
    n = len(t)
    left = np.linalg.inv(np.eye(n) + t @ adj(t))
    right = np.linalg.inv(np.eye(n) + adj(t) @ t)
    costs = (
        np.trace(left @ directions @ right @ adj(directions), axis1=1, axis2=2).real / n
    )
    assert min(costs) > -1e-10
    a = np.bincount(q, weights=np.diag(left).real, minlength=4) / n
    b = np.bincount(p, weights=np.diag(right).real, minlength=4) / n
    diff = (np.bincount(q, minlength=4) - np.bincount(p, minlength=4)) / n
    near(a - b, diff)
    near(np.dot(a, b), np.mean(costs))
    debt = np.minimum(a, b).sum()
    assert debt**2 <= 4 * costs.mean() + 1e-10
    near(debt, a.sum() - abs(diff).sum() / 2)
    return costs, a.sum(), debt


def search(u, p, q, steps=16):
    n = len(u)
    filt = q[:, None] == p[None, :]
    xs = (paulis(n) @ u) * filt
    mesh = np.exp(2j * pi * np.arange(8) / 8)
    t = np.zeros_like(u, dtype=complex)
    for i in range(steps):
        h, _, debt = curvature(t, xs, p, q)
        trial = t[None, None] + xs[:, None] * mesh[None, :, None, None]
        scores = logvalue(trial)
        # Use a deliberately short phase mesh. Test the circular average bound
        # on an independent much larger grid for the best curvature direction.
        if i in (0, steps // 2, steps - 1):
            x = xs[h.argmax()]
            fine = t + np.exp(2j * pi * np.arange(256) / 256)[:, None, None] * x
            assert logvalue(fine).mean() + 1e-9 >= logvalue(t) + h.max() / 9
            st = 0.0005
            check = logvalue(t + st * (1j ** np.arange(4))[:, None, None] * x).mean()
            near((check - logvalue(t)) / st**2, h.max(), 1e-6)
        assert scores.max() >= logvalue(t) + debt * debt / 36 - 1e-10
        t = trial[np.unravel_index(scores.argmax(), scores.shape)]
    return t


def action(z):
    n = len(z)
    idx = np.arange(n)
    j = (idx + n // 2) % n
    g = (1 - z.conj() * z[j]) / 2
    a = (
        np.eye(n)[j, :]
        * np.divide(g.conj(), abs(g), out=np.ones_like(g), where=abs(g) > 1e-12)[
            :, None
        ]
    )
    b = np.eye(n)[j, :]
    near(a, adj(a))
    return a, b, abs(g).mean()


def play(tc, u, p, q, levels, mode=0):
    # tc converts the input eigenbasis into coordinate space.
    n = len(q)
    if mode == 0:
        l, s, r = np.linalg.svd(tc)
        c = (l * (s / np.sqrt(1 + s * s))) @ r
    else:
        c = walk(tc, mode)
    assert np.linalg.norm(c, ord=2) < 1 + 1e-10
    d = 1 - np.linalg.norm(c) ** 2 / n
    c0 = c @ adj(u)
    a, b, best = action(levels[q])
    aa = adj(c0) @ a @ c0
    bb = c0.T @ b @ c0.conj()
    near(aa, adj(aa))
    near(bb, adj(bb))

    def physical(x, y):
        v = (u * levels[p]) @ adj(u)
        prod = np.kron(x, y)
        phi = np.eye(n).flatten() / np.sqrt(n)
        psi = v.flatten() / np.sqrt(n)
        return ((phi @ prod @ phi - psi.conj() @ prod @ psi) / 2).real

    score = physical(aa, bb)
    wrong = physical(aa, adj(c0) @ b @ c0)
    assert score >= best - 2 * d - 1e-9
    original = action(levels[p])[2]
    loss = abs(np.bincount(q, minlength=4) - np.bincount(p, minlength=4)).sum() / n
    assert abs(original - best) <= loss + 1e-10
    return original, best, d, score, wrong


def walk(t, steps):
    """Build the doubled Hermitian matrix and its walk as literal dense matrices."""
    n = len(t)
    ident = np.eye(n)
    full = np.block([[ident, t], [adj(t), -ident]])
    scale = 1 + np.linalg.norm(t)
    h = full / scale
    lam, v = np.linalg.eigh(h)
    root = (v * np.sqrt(np.maximum(0, 1 - lam * lam))) @ adj(v)
    j = np.block([[h, root], [root, -h]])
    near(j @ j, np.eye(4 * n))
    w = j.copy()
    w[2 * n :] *= -1
    # Exact discrete phase estimates via Fourier coefficients of the grid scores.
    hval = scale * np.cos(2 * pi * np.arange(steps) / steps)
    clip = np.clip(hval, -1, 1)
    logs = 2 * np.log(np.maximum(1, abs(hval)))
    rem = 1 / np.maximum(1, abs(hval)) ** 2
    f = np.stack([clip, logs, rem])
    coeff = np.fft.fft(f, axis=1) / steps
    cur = np.eye(4 * n, dtype=complex)
    out = coeff[:, 0, None, None] * cur[: 2 * n, : 2 * n]
    for k in range(1, steps):
        cur = cur @ w
        positive = cur[: 2 * n, : 2 * n] * coeff[:, k, None, None]
        out += (1 - k / steps) * (positive + adj(positive))
    kr = np.trace(out, axis1=1, axis2=2).real / (2 * n)
    if steps >= 256:
        near(kr[1], logvalue(t), 0.1)
        near(kr[2], np.mean(1 / (1 + np.linalg.svd(t, compute_uv=False) ** 2)), 0.06)
    return out[0, :n, n:]


def fuzzy():
    """Hostile boundaries with repeated eigenvalues. Choose a shift using the
    finite Fourier histogram only. Measure errors on the full eigenlabel space."""
    checked = 0
    for n in [8, 16, 32]:
        for bins in [4, 8]:
            shifts = 8
            points = 1024
            centers = np.arange(points) / points
            a = np.arange(points)
            for ph in [
                np.arange(n) / (bins * shifts),
                np.full(n, 1 / bins),
                rng.random(n),
            ]:
                z = np.exp(2j * pi * ph)
                q = abs(np.fft.fft(z[:, None] ** a[None, :], axis=1) / points) ** 2
                h = np.mean(z[:, None] ** a[None, :], axis=0)
                h[1:] *= 2 * (1 - a[1:] / points)
                avg = np.fft.fft(h).real / points
                near(q.mean(axis=0), avg)

                def cost(offset, points=points, bins=bins, shifts=shifts, a=a, avg=avg):
                    r = points // (bins * shifts)
                    x = (a - offset * r) % (points // bins)
                    dist = np.minimum(x, points // bins - x)
                    return avg[dist <= r / 4].sum()

                pick = min(range(shifts), key=cost)

                def code(x, bins=bins, pick=pick, shifts=shifts):
                    return np.floor(x * bins - pick / shifts).astype(int) % bins

                probs = q @ np.eye(bins)[code(centers)]
                sharp = np.eye(bins)[code(ph)]
                bad = 1 - (probs * sharp).sum() / n
                assert bad <= cost(pick) + 8 * bins * shifts / points
                u = basis(n)
                group = np.arange(n) % bins
                direct = sharp.T[group]
                soft = probs.T[group]
                err = np.linalg.norm((soft - direct) * u) ** 2 / n
                assert err <= 2 * bad + 1e-10
                checked += 1
    print("finite phase boundaries", checked)


def controls():
    levels = np.exp(2j * pi * np.array([0.01, 0.288, 0.48, 0.817]))
    results = []
    actual = []
    for counts, target in [
        ([3, 1, 2, 2], [3, 1, 2, 2]),
        ([3, 1, 2, 2], [2, 2, 2, 2]),
        ([2, 0, 1, 5], [2, 0, 1, 5]),
        ([1, 6, 0, 1], [1, 5, 1, 1]),
        ([5, 1, 2, 8], [5, 1, 2, 8]),
        ([7, 3, 3, 3], [6, 4, 2, 4]),
    ]:
        p = np.repeat(np.arange(4), counts)
        q = np.repeat(np.arange(4), target)
        for name, u in [("plain", np.eye(len(p))), ("dense", basis(len(p)))]:
            t = search(u, p, q)
            values = play(t, u, p, q, levels)
            results.append(values)
            for k in [16, 64, 512]:
                actual.append(play(t, u, p, q, levels, k))
            if counts == target and counts[0] == 3:
                print(
                    "8 labels",
                    name,
                    "ideal, coordinate, deficit, actual, wrong partner",
                    np.round(values, 8),
                )
                print("finite controls", np.array(actual[-3:])[:, 3])
    print(
        "fixed pairs",
        len(results),
        "walk tests",
        len(actual),
        "greatest corrected minus wrong",
        max(y[-2] - y[-1] for y in results),
    )


def seed_list():
    # Polynomial evaluation over F32, binary characters on twelve bits.
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & 32:
                x ^= 37
            y >>= 1
        return z

    table = np.zeros(1 << 12)
    for x in range(32):
        if x:
            assert len({mul(x, y) for y in range(32)}) == 32
        for y in range(32):
            z = y
            word = 0
            for _ in range(12):
                word = word * 2 + (z & 1)
                z = mul(x, z)
            table[word] += 1 / 1024
    for k in range(12):
        a = table.reshape(-1, 2, 1 << k)
        a[:, 0], a[:, 1] = a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]
    assert table[0] == 1 and max(abs(table[1:])) <= 11 / 32
    print("nontrivial directions", len(table) - 1, "largest bias", max(abs(table[1:])))


def compressed_walk():
    # Literal QPE, XOR bin, undo QPE. Keep clock and bin outputs before
    # coherent selection. Test the projected powers of the actual walk.
    n, bins, count = 4, 2, 8
    labels = np.array([0, 1, 1, 1])
    size = n * bins * count
    ham = np.arange(count)
    h = np.kron(had(count) / np.sqrt(count), np.eye(n))
    four = np.kron(np.fft.fft(np.eye(count), axis=0) / np.sqrt(count), np.eye(n))

    def toggled(v):
        ix = np.arange(2 * len(v))
        return np.eye(len(ix))[ix ^ (np.tile(v, 2) * len(v))]

    copy = toggled(np.repeat(ham // 4, n))
    for turns in [
        np.array([0.01, 0.71, 0.992, 0.76]),
        np.array([0.25, 0.25, 0.5, 0.625]),
    ]:
        u = basis(n)
        phase = np.exp(2j * pi * turns)
        theta = (u * phase) @ adj(u)
        ctrl = np.zeros((n * count, n * count), complex)
        for j in ham:
            ids = slice(n * j, n * (j + 1))
            ctrl[ids, ids] = np.linalg.matrix_power(theta, int(j))
        prob = abs(np.fft.fft(phase[:, None] ** ham, axis=1) / count) ** 2
        target = (prob @ np.eye(bins)[ham // 4]).T[labels]
        estimate = np.kron(np.eye(bins), four @ ctrl @ h)
        preprocess = adj(estimate) @ copy @ estimate
        finish = toggled(np.tile(labels, count))
        signs = [np.diag(np.r_[np.ones(size), -np.ones(size)])]
        t = np.zeros((n, n), complex)
        for shift, seq in enumerate([0, 3, 11]):
            v = (1j**shift) * paulis(n)[seq]
            a = finish @ np.kron(np.eye(bins * count), v) @ preprocess
            x = ((v @ u) * target) @ adj(u)
            near(a[:n, :n], x)
            t += x
            z = np.zeros_like(a)
            signs.append(np.block([[z, a], [adj(a), z]]))
        size0 = 2 * size
        select = np.zeros((4 * size0, 4 * size0), complex)
        for j, s in enumerate(signs):
            ids = slice(j * size0, (j + 1) * size0)
            select[ids, ids] = s
        uniform = np.kron(had(4) / 2, np.eye(size0))
        unit = uniform @ select @ uniform
        near(unit @ unit, np.eye(len(unit)))
        keep = np.r_[np.arange(n), size + np.arange(n)]
        comp = np.block([[np.eye(n), t], [adj(t), -np.eye(n)]]) / 4
        near(unit[np.ix_(keep, keep)], comp)
        w = -unit
        w[keep] *= -1
        lo = np.eye(2 * n)
        cur = comp
        v = np.eye(len(unit))[:, keep]
        for _ in range(16):
            v = w @ v
            near(v[keep], cur)
            near(v[keep].trace() / (2 * n), cur.trace() / (2 * n))
            lo, cur = cur, 2 * comp @ cur - lo
    print("physical filters", 6, "projected powers", 32)


if __name__ == "__main__":
    seed_list()

    one_direction()
    fuzzy()
    controls()
    compressed_walk()
