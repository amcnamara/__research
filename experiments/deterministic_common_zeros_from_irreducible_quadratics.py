"""Two uses of the same multiplicative character, on opposite sides of a matrix.

Explicit lists of coefficients, intermediate lengths or proof dimensions are
permitted here. For production lengths these arrays are enormous. All fields
use the first primitive binary polynomial of the requested degree.
"""

from dataclasses import dataclass
from math import isqrt

import numpy as np
from joint_cover_on_reindexed_demand_checks import basis
from normalized_demand_rows_with_one_private_multiplier import inverse


def logarithms(Q):
    """Tables for F_Q, with generator T modulo a primitive polynomial."""
    if Q < 16 or Q & (Q - 1) or (Q - 1) % 15:
        raise ValueError("expected a power of 16")
    for f in range(Q + 1, 2 * Q, 2):
        powers = []
        logs = [-1] * Q
        x = 1
        for i in range(Q - 1):
            if logs[x] != -1:
                break
            logs[x] = i
            powers.append(x)
            x = (x << 1) ^ (f if x * 2 >= Q else 0)
        if len(powers) == Q - 1 and x == 1:
            return f, tuple(powers), tuple(logs)
    raise ValueError("missing primitive polynomial")


def evaluation(Q, points):
    """Columns in (linear,constant) coefficient order, both increasing."""
    poly, powers, logs = logarithms(Q)

    def mul(a, b):
        return 0 if not a or not b else powers[(logs[a] + logs[b]) % (Q - 1)]

    result = []
    cols = []
    for linear in range(1, Q):
        terms = [mul(x, x) ^ mul(x, linear) for x in range(Q)]
        missing = sorted(set(range(Q)) - set(terms))
        assert len(missing) == Q // 2
        cols.extend((linear, b) for b in missing)
        result.extend([logs[b ^ terms[x]] % 15 for x in points] for b in missing)
    return poly, cols, np.asarray(result, dtype=np.int64).T


def projective(M, q):
    """Mark columns which the scaled example will include in its reserve."""
    keys = {}
    extra = []
    for i, col in enumerate(M.T):
        first = next((int(x) % q for x in col if x % q), 0)
        v = tuple(int(x) for x in (col * pow(first, -1, q) % q)) if first else ()
        if not v or v in keys:
            extra.append(i)
        else:
            keys[v] = i
    return extra


def sizes(d, c=1):
    """Main asymptotic construction. c is a fixed positive integer."""
    if d < 1 or c < 1:
        raise ValueError("positive length and exponent required")
    Q = 2**20
    while Q < d**c:
        Q *= 2**20
    B = Q * (Q - 1) // 2
    return Q, B, d * B


def trace_points(Q):
    """Image of t -> t^32 + t, in the binary representation used below."""
    _, powers, logs = logarithms(Q)
    A = {x ^ powers[32 * logs[x] % (Q - 1)] for x in range(1, Q)}
    assert len(A) * 32 == Q and 0 in A
    return tuple(sorted(A))


def generator(d, c=1):
    Q, B, _ = sizes(d, c)
    points = trace_points(Q)
    _, cols, G = evaluation(Q, points)
    assert len(cols) == B
    return G


def scaled():
    """A shorter test. Character count as in the proof, distance by direct columns."""
    f, cols, M = evaluation(256, range(15))
    assert f == 285 and len(cols) == 32640
    G = M[:, :32600]
    special = sorted(set(projective(G, 3) + projective(G, 5)))
    assert len(special) <= 310 and 2 * (40 + 312) * 15 < 256 * (255 - 14 * 15)
    omit = set(special)
    order = special + [i for i in range(G.shape[1]) if i not in omit]
    return G[:, order], special


def independent(q, G, skip):
    """Pivot columns after the local reserve, without assuming a special order."""
    chosen = []
    R = G.copy() % q
    for j in range(skip, G.shape[1]):
        i = len(chosen)
        t = next((a for a in range(i, len(G)) if R[a, j]), None)
        if t is None:
            continue
        R[[i, t]] = R[[t, i]]
        R[i] = R[i] * pow(int(R[i, j]), -1, q) % q
        x = R[:, j].copy()
        x[i] = 0
        R = (R - x[:, None] * R[i]) % q
        chosen.append(j)
        if i + 1 == len(G):
            return chosen
    raise ValueError("old constant and rows do not survive puncturing")


@dataclass
class Local:
    q: int
    table: np.ndarray
    cut: int
    columns: list
    inverse: np.ndarray
    predict: np.ndarray
    free: np.ndarray

    @classmethod
    def build(cls, q, G, cut):
        T = np.vstack((np.ones(G.shape[1], dtype=np.int64), G)) % q
        piv = independent(q, T, cut)
        V = inverse(q, T[:, piv])
        idx = np.arange(T.shape[1]) >= cut
        idx[piv] = False
        free = np.flatnonzero(idx)
        return cls(q, T, cut, piv, V, V @ T % q, free)

    def old(self, w):
        return int(w[self.columns] @ self.inverse[:, 0]) % self.q

    def residual(self, w):
        r = (w - w[self.columns] @ self.predict) % self.q
        return np.r_[r[self.free], r[: self.cut].sum() % self.q]

    def rows(self, offset):
        # One row for each nonpivot tail digit, then the sum on the prefix.
        for j in self.free:
            rr = {offset + int(j): 1}
            for i, v in zip(self.columns, self.predict[:, j], strict=True):
                if v:
                    rr[offset + i] = int(-v) % self.q
            yield rr
        end = dict.fromkeys(range(offset, offset + self.cut), 1)
        for i, v in zip(
            self.columns, self.predict[:, : self.cut].sum(axis=1) % self.q, strict=True
        ):
            if v:
                end[offset + i] = int(-v) % self.q
        yield end


class CheckPrint:
    """A systematic orientation for one prime. Supports arbitrary old row order."""

    def __init__(self, q, G, d, checks):
        if q not in (3, 5) or len(G.shape) != 2 or G.shape[1] % 100:
            raise ValueError("expected both residues on a whole number of hundreds")
        self.q = q
        self.B = G.shape[1]
        self.d = d
        self.checks = tuple(tuple(int(x) % q for x in row) for row in checks)
        h = len(basis(q, self.checks, d))
        self.dimension = h
        t = self.B // 100 - len(G)
        if t < 3:
            raise ValueError("too few reserve columns")
        self.lower = Local.build(q, G, t)
        self.upper = Local.build(q, G, t + 1)
        self.local = [self.lower if i < h else self.upper for i in range(d)]
        self.length = d * self.B
        self.rank = d * (self.B // 100)
        assert self.rank == h + sum(len(G) + b.cut - 1 for b in self.local)

    def rows(self):
        for i, b in enumerate(self.local):
            yield from b.rows(i * self.B)
        yield from self.cross()

    def cross(self):
        """Only the transported old rows."""
        for check in self.checks:
            row = {}
            for i, (a, b) in enumerate(zip(check, self.local, strict=True)):
                if a:
                    for j, v in zip(b.columns, b.inverse[:, 0], strict=True):
                        if v:
                            row[i * self.B + j] = a * int(v) % self.q
            yield row

    def lift(self, old):
        if len(old) != self.d:
            raise ValueError("wrong old length")
        return np.repeat(np.asarray(old, dtype=np.int64), self.B) % self.q

    def decode(self, word, rhs=None):
        w = np.asarray(word, dtype=np.int64).reshape(self.d, self.B) % self.q
        if any(np.any(b.residual(r)) for b, r in zip(self.local, w, strict=True)):
            raise ValueError("bad local checks")
        x = [b.old(r) for b, r in zip(self.local, w, strict=True)]
        if rhs is None:
            rhs = (0,) * len(self.checks)
        if any(
            (sum(a * z for a, z in zip(check, x, strict=True)) - y) % self.q
            for check, y in zip(self.checks, rhs, strict=True)
        ):
            raise ValueError("bad old checks")
        return x


def certificate(q, N, checks, c=1):
    """Verify full dimension and the distance guarantee on a printed order.

    Input is the public matrix itself as a sequence of sparse check rows.
    The implementation uses exact Python integers in elimination.
    """
    if q not in (3, 5) or N <= 0 or N % 100 or c < 1:
        return False
    Q = 2**20
    while Q * (Q - 1) // 2 <= N:
        B = Q * (Q - 1) // 2
        if N % B == 0 and sizes(N // B, c)[0] == Q:
            break
        Q *= 2**20
    else:
        return False
    G = generator(N // B, c)
    return isqrt(Q) // 64 + 1 if accepts(q, N, checks, G) else False


def accepts(q, N, checks, G):
    """Test local annihilation and the prescribed printed rank for a known table."""
    B = G.shape[1]
    if N % B or N % 100:
        return False
    pivots = {}
    for check in checks:
        if any(i < 0 or i >= N for i in check):
            return False
        r = {i: int(a) % q for i, a in check.items() if a % q}
        for block in {i // B for i in r}:
            cols = [i for i in r if i // B == block]
            if any(sum(r[i] * int(row[i % B]) for i in cols) % q for row in G):
                return False
        while r:
            i = max(r)
            if i not in pivots:
                a = pow(r[i], -1, q)
                pivots[i] = {j: (b * a) % q for j, b in r.items()}
                break
            a = r[i]
            for j, b in pivots[i].items():
                v = (r.get(j, 0) - a * b) % q
                if v:
                    r[j] = v
                else:
                    r.pop(j, None)
    return len(pivots) == 99 * N // 100
