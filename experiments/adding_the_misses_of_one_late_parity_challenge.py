"""A common herald that misses both lists on every interior cut.

Use scaled amplitudes. The measured work vectors on all retained records have
Gaussian integer coordinates. The SVD is an independent floating-point check.
"""

from fractions import Fraction as F
from math import sqrt

import numpy as np


def mul(x, y, k):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & (1 << k):
            x ^= {4: 19, 9: 529}[k]
        y >>= 1
    return z


def cube(x, k):
    return mul(mul(x, x, k), x, k)


def sign(a, x):
    return 1 - 2 * ((a & x).bit_count() % 2)


def reply(a):
    X = np.array([[0, 1], [1, 0]])
    Z = np.diag([1, -1])
    Y = np.array([[0, -1j], [1j, 0]])
    left, right = (X, Y) if sign(a, 3) < 0 else (Z, Z if a else np.eye(2))
    return sign(a, 15) * np.kron(left, right)


def moments():
    operators = np.stack([reply(j) for j in range(16)])
    assert np.array_equal(operators[0] @ operators[1], -operators[1] @ operators[0])
    assert (operators @ operators == np.eye(4)).all()
    parity = np.array([[sign(j, cube(i, 4)) for i in range(16)] for j in range(16)])
    first = np.einsum("jx,jrs->xrs", parity, operators) / 16
    square = np.zeros_like(first)
    for j, k in np.ndindex(16, 16):
        assert (parity[j] * parity[k] == parity[j ^ k]).all()
        square += parity[j ^ k, :, None, None] * (operators[j].conj().T @ operators[k])
    assert (square == 256 * first @ first).all()
    assert ((square[9] / 256) != np.eye(4)).any()
    return first, parity


def matrix(raw, cut):
    # Group each endpoint's flag and work qubit before flattening the cut.
    return raw.reshape((2,) * 6).transpose(3, 4, 2, 1, 0, 5).reshape(2 ** (cut + 1), -1)


def score(v, c, w):
    return np.einsum("xr,xrs,xs->x", v.conj(), c, w).real


def lists(cut, n):
    # Scaled rank-one component has fair internal flags and rare endpoint ones.
    left = [F(n - 1 if not i & 1 else 1, n * 2 ** (cut - 1)) for i in range(2**cut)]
    right = [
        F(n - 1 if j < 2 ** (3 - cut) else 1, n * 2 ** (3 - cut)) for j in range(2 ** (4 - cut))
    ]
    assert sum(left) == sum(right) == 1
    misses = [left[i % (1 << cut)] <= F(1, n) and right[i >> cut] <= F(1, n) for i in range(16)]
    return np.array(left, dtype=float), np.array(right, dtype=float), np.array(misses)


def masked_norm(t, alpha, gamma, filter_sign, parity, bound):
    entries = (parity * filter_sign).reshape(16, -1, len(alpha)).transpose(0, 2, 1)
    weighted = entries * np.sqrt(np.outer(alpha, gamma))
    op = np.linalg.svd(weighted, compute_uv=False)[:, 0].mean()
    # Compare against the fourth trace, not its square.
    trace = (np.linalg.norm(weighted @ weighted.transpose(0, 2, 1), axis=(1, 2)) ** 2).mean()
    assert op**4 <= trace * (1 + 1e-9) and trace <= 3 / t + 1e-12
    assert abs(bound) <= op * (1 + 1e-10)


def many(n, adverse):
    c, parity = moments()
    scale = 4 * (1 + n * n)
    g = np.zeros((16, 4), complex)
    e = np.zeros_like(g)
    for x in range(16):
        d = (x & 1) + (x >> 3)
        g[x, 0] = sqrt((n - 1) ** (2 - d))
        if d == 2:
            e[x, 3] = 1j if x == 9 or (x == 15 and adverse) else -1j
    v = g + e
    keep = np.isin(np.arange(16), [9, 11, 15])
    mass = (abs(v[keep]) ** 2).sum(axis=1)
    assert (mass == 2).all()
    p = F(6, scale)
    tau = F(4, scale)
    signed = score(v, c, v)
    if adverse:
        assert np.array_equal(8 * signed[keep], [15, 15, -1])
    else:
        assert (8 * signed[keep] == 15).all()
    bias = F(int(8 * sum(signed[keep])), 48)
    absolute = F(int(8 * sum(abs(signed[keep]))), 48)
    assert (bias, absolute) == ((F(29, 48), F(31, 48)) if adverse else (F(15, 16),) * 2)
    mixed = 2 * score(e, c, g)
    assert (abs(mixed[keep]) == 1).all()
    assert (score(e, c, e)[keep] == 3 / 8).all()
    assert (score(g, c, g)[keep] == 1 / 2).all()
    assert (score(g, c @ c, g)[keep] == 1 / 2).all()
    assert (signed[keep] == score(e, c, e)[keep] + mixed[keep] + score(g, c, g)[keep]).all()
    costs = []
    for j in range(1, 4):
        rows = matrix(v, j)
        left, s, right = np.linalg.svd(rows, full_matrices=False)
        assert abs(s[0] / (2 * n) - 1) < 1.0e-12 and abs(s[1:] @ s[1:] - 4) < 1.0e-6
        np.testing.assert_allclose(
            np.outer(left[:, 0] * s[0], right[0]), matrix(g, j), atol=1.0e-7, rtol=1.0e-10
        )
        alpha, gamma, miss = lists(j, n)
        assert miss[keep].all()
        ones = keep & miss
        signed_filter = ones * np.sign(signed)
        first = F(int(2 * sum(abs(score(g, c, g)[ones]))), 2 * scale)
        square = F(int(2 * sum(score(g, c @ c, g)[ones])), 2 * scale)
        assert first == square == F(3, 2 * scale)
        for filt, moment in (
            (signed_filter, abs(signed_filter @ score(g, c, g)) / scale),
            (ones, square),
        ):
            masked_norm(n, alpha, gamma, filt, parity, float(moment) * scale / (4 * n * n))
        costs.append((tau, first, square))
    total, first, square = (sum(col) for col in zip(*costs))
    paid = 3 * p * absolute
    if not adverse:
        assert paid > total + first and paid == total * F(45, 32)
    assert paid <= total + first + 2 * sqrt(total * square)
    assert paid <= total + first + 2 * sqrt(3 * p * square)
    print("N, flip, p, signed, absolute, missed/tail", n, adverse, p, bias, absolute, paid / total)


def adapt():
    # Two independent uniform b-bit totals, with an extra fair guess between.
    # Every x occurs q times and both central cuts miss, for either guess.
    q = 512
    values = [cube(x, 9) for x in range(q)]
    assert len(set(values)) == q
    target = np.array([[sign(a, z) for a in range(q)] for z in values])
    signal = target[:, :, None] * np.array([1, -1])
    assert np.all((signal == 1).sum(axis=2) == 1)
    assert np.abs(signal.mean(axis=1)).mean() == 1 / q
    adaptive = signal == 1
    assert (adaptive * signal).mean() == 0.5
    assert (1 / 2) ** 4 > 3 / q
    print(
        "true absolute, adaptive positive, envelope",
        1 / q,
        (adaptive * signal).mean(),
        (3 / q) ** 0.25,
    )


def small_bias():
    m = 4099
    b = 4097
    beta = F(1, 2**256)
    p = F(1, 36)
    zeta = p * beta / (m * m)
    assert zeta**4 > 3 * F(1, 2**1146)
    assert (m - 1) * zeta * p ** (-1) <= beta / m
    assert m * (m + 1) // 2 <= 2**24
    L = b - 256 - 24 - 1 - 2 * 1146
    assert L - 2 == 1522
    # Older substitution at zeta ≤ beta² and at zeta > beta², respectively.
    assert 8 * 512 + 1 >= b and 2 * (m - 1) >= b
    # Positive comparison is achievable under a coherent tagged alternative.
    assert p * beta < F(1, 2) and L - 2 <= m - 1
    print("uniform charge in units of beta", L - 2, m - 1)


if __name__ == "__main__":
    for n in (8, 257, 1048577):
        for flip in (False, True):
            many(n, flip)
    adapt()
    small_bias()
