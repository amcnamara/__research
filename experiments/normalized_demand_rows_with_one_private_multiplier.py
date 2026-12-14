"""A dual basis with a public right side and one multiplier per private row.

Pass the ordinary signed outer host and both short coordinate sections.
This small-matrix reference code materializes every row. The growing
row oracle uses the same interpolation functionals on demand.
"""

from dataclasses import dataclass

import numpy as np
from linear_support_by_two_recovered_evaluation_spaces import Layer


def inverse(q, A):
    """Dense modular inverse, for the local change of coordinates only."""
    n = len(A)
    m = np.concatenate((np.asarray(A, dtype=np.int64) % q, np.eye(n, dtype=np.int64)), axis=1)
    for i in range(n):
        j = next((j for j in range(i, n) if m[j, i]), None)
        if j is None:
            raise ValueError("singular local basis")
        m[[i, j]] = m[[j, i]]
        m[i] = m[i] * pow(int(m[i, i]), -1, q) % q
        pivot = m[:, i].copy()
        pivot[i] = 0
        m = (m - pivot[:, None] * m[i]) % q
    return m[:, n:]


def interpolation(layer, ids):
    """Lagrange evaluations, plus the leading coefficient functionals."""
    ids = tuple(ids)
    D = layer.blocks
    if len(set(ids)) != len(ids) or not ids or not set(ids) <= set(range(D)):
        raise ValueError("distinct interpolation points required")
    zero, one = layer.vector(0), layer.vector(1)
    pts = [layer.vector(i) for i in range(D)]

    def sub(x, y):
        return tuple((a - b) % layer.q for a, b in zip(x, y, strict=True))

    mul = layer.mul
    inv = []
    for j in ids:
        r = one
        for i in ids:
            if i != j:
                r = mul(r, sub(pts[j], pts[i]))
        inv.append(reciprocal(layer, r))
    rows = []
    for i, a in enumerate(pts):
        if i in ids:
            rows.append(tuple(one if j == i else zero for j in ids))
            continue
        # Prefix and suffix products exclude one root at a time.
        factors = [sub(a, pts[j]) for j in ids]
        prefix = [one]
        for f in factors:
            prefix.append(mul(prefix[-1], f))
        suffix = one
        row = []
        for j in reversed(range(len(ids))):
            row.append(mul(inv[j], mul(suffix, prefix[j])))
            suffix = mul(suffix, factors[j])
        rows.append(tuple(reversed(row)))
    return tuple(rows), tuple(inv)


def reciprocal(layer, x):
    if not any(x):
        raise ZeroDivisionError("zero denominator")
    r = layer.vector(1)
    e = layer.q**layer.size - 2
    while e:
        if e & 1:
            r = layer.mul(r, x)
        x = layer.mul(x, x)
        e //= 2
    return r


class Products:
    """Matrices of the linear maps u ↦ a*u."""

    def __init__(self, layer):
        self.layer = layer
        self.cache = {}

    def __call__(self, a):
        if a not in self.cache:
            L = self.layer
            self.cache[a] = np.array(
                [L.mul(a, L.vector(L.q**j)) for j in range(L.size)], dtype=np.int64
            ).T
        return self.cache[a]


@dataclass
class Rows:
    q: int
    width: int
    mandatory: tuple
    public: np.ndarray
    private: dict
    evaluations: np.ndarray
    residuals: np.ndarray
    upper: Layer
    z: tuple

    def block(self, i, a):
        """All rows indexed by i. No argument for any other multiplier."""
        if i not in self.private or not any(a):
            raise ValueError("need a nonzero private multiplier")
        return (self.residuals[i] - Products(self.upper)(a) @ self.evaluations[i]) % self.q

    def assemble(self, mult):
        if tuple(mult[i] for i, _ in self.mandatory) != tuple(a for _, a in self.mandatory):
            raise ValueError("different public multipliers")
        return np.vstack([self.public] + [self.block(i, mult[i]) for i in self.private])

    def recover(self, i, j, row):
        """Read the j-th row of block i alone, by testing constant symbols."""
        t = self.upper
        m = self.width
        target = []
        for u in range(t.size):
            b = t.vector(t.q**u)
            f = 0
            for k, a in self.mandatory:
                val = t.lift(t.mul(a, b))
                f += sum(int(c) * d for c, d in zip(row[k * m : (k + 1) * m], val, strict=True))
            target.append(-f % self.q)
        # Direct inversion of the nondegenerate multiplication pairing.
        proj = Products(t)
        test = np.vstack([proj(t.vector(t.q**u))[j] for u in range(t.size)])
        a = tuple(int(x) for x in (inverse(self.q, test) @ target) % self.q)
        if not any(a) or not np.array_equal(self.block(i, a)[j], row):
            raise ValueError("not an issued row")
        return a


def normalize(outer, base, lower, upper, K, partial, zero_pads, anchors, scalar, known):
    """Build normalized checks. 'known' supplies only the announced pivots.

    outer is the unamplified Support. All unknown coordinates live off
    the source, the K+1 old-zero interpolation points and the scalar pivot.
    """
    q = upper.q
    D = upper.blocks
    d = outer.blank.size
    anchors = tuple(anchors)
    zero_pads = set(zero_pads)
    mandatory = tuple(range(d)) + anchors + (scalar,)
    if not (
        set(anchors) <= zero_pads <= set(range(d, D))
        and len(anchors) == K + 1
        and len(set(anchors)) == K + 1
        and scalar in range(d, D)
        and scalar not in zero_pads
        and 0 <= partial < upper.size
        and 0 < K < D
        and K + int(bool(partial)) <= upper.degree_bound
        and lower.blocks == D
        and lower.q == q
    ):
        raise ValueError("invalid interpolation layout")
    if set(known) != set(mandatory) or not all(map(any, known.values())):
        raise ValueError("exactly the nonzero public list required")
    h, s = lower.size, upper.size
    local = tuple(base) + lower.lifts + upper.lifts
    m = len(local)
    N = D * m
    if np.shape(local) != (m, m):
        raise ValueError("expected nested basis")
    T = inverse(q, np.array(local).T)
    V = T[-s:]
    W = T[-s - h : -s]
    z = tuple(int(a) for a in V.sum(axis=1) % q)
    b = W.sum(axis=1) % q
    k = next(i for i, x in enumerate(z) if x)
    unit = pow(z[k], -1, q)
    points, top = interpolation(upper, anchors)
    prod = Products(upper)
    evaluations = np.zeros((D + 1, s, N), dtype=np.int64)
    for j, i in enumerate(anchors):
        scale = reciprocal(upper, known[i])
        for r, p in enumerate((*points, top)):
            evaluations[r, :, i * m : (i + 1) * m] = prod(upper.mul(p[j], scale)) @ V % q

    checks = [evaluations[D, partial:]]
    residuals = np.zeros((D, s, N), dtype=np.int64)
    low = np.zeros((D, h, N), dtype=np.int64)
    old = np.zeros((D, N), dtype=np.int64)
    for i in range(D):
        residuals[i, :, i * m : (i + 1) * m] = V
        low[i, :, i * m : (i + 1) * m] = W
    for i in (*range(d), scalar):
        v = (residuals[i] - prod(known[i]) @ evaluations[i]) % q
        old[i] = unit * v[k] % q
        checks.append(np.delete((v - np.outer(z, old[i])) % q, k, axis=0))
    for i in range(d, D):
        if i not in zero_pads:
            old[i] = old[scalar]
    # First old constraints have the activation directions in their
    # original order. All following checks vanish on every old offset.
    checks.insert(0, np.asarray(outer.blank.left[q], dtype=np.int64) @ old[:d] % q)
    low = (low - b[None, :, None] * old[:, None, :]) % q
    residuals = (residuals - np.asarray(z)[None, :, None] * old[:, None, :]) % q

    # Arbitrary lower evaluation points. They do not require public
    # upper multipliers even if the lower dimension exceeds K+1.
    t = lower.degree_bound
    points = range(D - t, D)
    weights, _ = interpolation(lower, points)
    p = Products(lower)
    for i in range(D - t):
        v = low[i].copy()
        for j, f in zip(points, weights[i], strict=True):
            v -= p(f) @ low[j]
        checks.append(v % q)
    public = np.vstack(checks)
    free = [i for i in range(D) if i not in known]
    private = {i: len(public) + s * j for j, i in enumerate(free)}
    rank = D * len(base) + h * t + s * K + partial + outer.blank.number + 1
    assert len(public) + len(private) * s == N - rank
    return Rows(
        q,
        m,
        tuple((i, known[i]) for i in mandatory),
        public,
        private,
        evaluations,
        residuals,
        upper,
        z,
    )
