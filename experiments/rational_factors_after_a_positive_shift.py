"""Small exact checks for the precision transfer, given real factors in SymPy.

Not a factor finder. The maximum-minor searches are deliberately exhaustive.
"""

from itertools import combinations
from math import factorial, isqrt, lcm

from sympy import Matrix, Rational, eye, ones, simplify, sqrt, zeros


def norm(a):
    return max(map(abs, a), default=0)


def pivot_rows(a):
    """Rows giving a maximum absolute square minor on all columns."""
    return max(combinations(range(a.rows), a.cols), key=lambda s: abs(a[s, :].det()))


def positive(u, v, shift, limit):
    """Add one column and row, then change basis to move off the boundary."""
    assert min(u) >= 0 and min(v) >= 0 and 0 < shift <= 1
    u, v = u.copy(), v.copy()
    for i in range(v.rows):
        a = max(v[i, :])
        u[:, i] *= a
        if a:
            v[i, :] /= a
    assert norm(v) <= 1 and norm(u) <= limit
    r = v.rows
    alpha = shift / (4 * (r + 1) * limit)
    w = (ones(1, v.cols) - alpha * ones(1, r) * v) / (1 + r * alpha**2)
    x = (u + alpha * shift * ones(*u.shape)).row_join(
        shift * ones(u.rows, 1) - alpha * u * ones(r, 1)
    )
    y = (v + alpha * ones(r, 1) * w).col_join(w)
    return x.applyfunc(simplify), y.applyfunc(simplify)


def fixed_grid(a, h):
    """Compute the floor exactly in Q(sqrt(2)), including signed directions."""

    def down(t):
        e = (t * 2**h).expand()
        y = e.coeff(sqrt(2))
        x = e - y * sqrt(2)
        den = lcm(x.q, y.q)
        coeff = int(y * den)
        rt = isqrt(2 * coeff * coeff)
        return Rational((int(x * den) + (rt if coeff >= 0 else -1 - rt)) // den, 2**h)

    return a.applyfunc(down)


def rationalize(hits, epsilon, u, v, b):
    """Inputs factor hits - epsilon J. Return rational factors at 2^-b."""
    p, target = u.cols + 1, Rational(1, 2**b)
    assert 0 < 2 * target <= epsilon <= 1
    one = ones(*hits.shape)
    assert (u * v - hits + epsilon * one).applyfunc(simplify).is_zero_matrix
    assert all(t.is_Integer and t >= 1 for t in hits)
    limit = max(hits) + 2
    x, y = positive(u, v, epsilon - target, limit)
    margin = target**2 / (4 * p * limit)
    assert margin <= min(min(x), min(y)) and max(norm(x), norm(y)) <= limit
    a = hits - target * one
    assert (x * y - a).applyfunc(simplify).is_zero_matrix

    k = a.rank()
    i = a.T.rref()[1]
    j = pivot_rows(a[i, :].T)
    q = a[i, j].inv() * a[i, :]
    assert norm(q) <= 1 and a[:, j] * q == a
    null = x.nullspace()
    n = Matrix.hstack(*null) if null else zeros(p, 0)
    d = n.cols
    ids = pivot_rows(n)
    select = eye(p)[ids, :]
    if d:
        n = (n * n[ids, :].inv()).applyfunc(simplify)
    assert norm(n) <= 1 and select * n == eye(d)
    free = (select * (y - y[:, j] * q)).applyfunc(simplify)
    assert (y - y[:, j] * q - n * free).applyfunc(simplify).is_zero_matrix

    scale = factorial(k) * limit**k * 2 ** (b * k)
    cost = 100 * p**4 * limit**3 * scale
    bits = int(2 * cost / margin).bit_length()
    a0, c, g, e = (fixed_grid(t, bits) for t in (x, y[:, j], n, free))
    z = a0 * (eye(p) - g * select)
    assert z * g == zeros(a.rows, d)
    approx = z * c
    correction = approx[i, :].inv() * z[i, :]
    out = z + (a[:, j] - approx) * correction
    right = c * q + g * e
    assert out * g == zeros(a.rows, d) and out * c == a[:, j]
    assert out * right == a and min(min(out), min(right)) >= margin / 2
    assert all(t.is_Rational for m in (out, right) for t in m)
    report = {
        "width": p,
        "rank": k,
        "kernel": d,
        "precision": bits,
        "denominator_bits": max(int(t.q).bit_length() for m in (out, right) for t in m),
        "needs_repair": a0 * right != a,
        "needs_core": z * right != a,
        "needs_kernel": a0 * g != zeros(a.rows, d),
    }
    return out, right, report
