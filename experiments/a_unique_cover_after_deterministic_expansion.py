"""Parsimonious affine and optimal fourfold homogeneous lifts before SAT."""

import numpy as np
from deterministic_common_zeros_from_irreducible_quadratics import (
    evaluation,
    independent,
    sizes,
    trace_points,
)
from joint_cover_on_reindexed_demand_checks import basis
from normalized_demand_rows_with_one_private_multiplier import inverse
from regular_covers_on_three_demand_sectors import PRIMES, Regular


def production(d, c=1):
    Q, B, _ = sizes(d, c)
    addresses = trace_points(Q)
    used = set(addresses)
    marker = next(x for x in range(Q) if x not in used)
    matrix = evaluation(Q, (*addresses, marker))[-1]
    assert matrix.shape[1] == B
    return matrix[:-1], matrix[-1], ()


def pilot(width):
    m = {500: 2, 32600: 7}[width]
    T = evaluation(256, range(m + 1))[-1][:, :width]
    G = T[:-1]
    move = np.flatnonzero(~(G % 3).any(axis=0) | ~(G % 5).any(axis=0)) if m == 7 else ()
    return G, T[m], tuple(map(int, move))


def sectors(tag):
    return np.where(tag % 3 != 2, 0, np.where(tag % 5 == 0, 1, np.where(tag % 5 == 4, 3, 2)))


def anchors(x, y):
    return [
        (s, t)
        for s in (1, 2)
        for t in (1, 2, 3, 4)
        if (t - y) % 5 and (t - 2 * y) % 5 and ((s - x) % 3 or y)
    ]


class Local:
    """One local linear chart. The coefficients at a group of reserve
    columns are 1,...,q-1 times an extra coordinate.
    """

    def __init__(self, q, G, parts, kept, groups, bonus):
        self.q = q
        self.groups = groups
        data = (parts == 0).astype(np.int64)
        anchor = (parts == (1 if q == 3 else 2)).astype(np.int64)
        if len(bonus):
            # The first two positions cost the quinary arm. The last one
            # links a ternary loss to a nonzero old quinary value.
            data[bonus] = [0, 0, -1] if q == 3 else [-1, -2, 1]
            anchor[bonus] = [0, 0, 1] if q == 3 else [1, 1, 0]
        self.U = np.vstack([data, anchor, G]) % q
        # Use no guaranteed copy or bonus position for any old pivot.
        self.piv = kept[independent(q, self.U[:, kept], 0)]
        self.inv = inverse(q, self.U[:, self.piv])
        self.pred = self.inv @ self.U % q
        self.first = groups[:, 0]
        keep = np.ones(len(parts), dtype=bool)
        keep[self.piv] = False
        keep[self.first] = False
        self.test = np.flatnonzero(keep)
        self.extra = {int(col): (int(g[0]), a) for g in groups for a, col in enumerate(g[1:], 2)}
        assert len(self.test) + len(groups) + len(G) + 2 == len(parts)

    def coefficient(self, j):
        return {int(i): int(x) for i, x in zip(self.piv, self.inv[:, j], strict=True) if x}

    def checks(self):
        for j in self.test:
            sig = self.pred[:, j]
            r = {int(j): 1}
            if j in self.extra:
                start, a = self.extra[j]
                sig = (sig - a * self.pred[:, start]) % self.q
                r[start] = -a % self.q
            r.update({int(i): int(-x) % self.q for i, x in zip(self.piv, sig, strict=True) if x})
            yield r

    def read(self, x):
        msg = x[self.piv] @ self.inv % self.q
        residue = (x - msg @ self.U) % self.q
        pairs = residue[self.first, None] * np.arange(1, self.q)
        residue[self.groups] -= pairs
        if np.any(residue % self.q):
            raise ValueError("bad local check")
        return msg


class Unique(Regular):
    """Inherit only the global consistency, target and original equation tests."""

    def __init__(self, G, tag, moved, rows, d, *, homogeneous):
        if d < 1 or G.shape[1] != len(tag) or len(tag) % 100:
            raise ValueError("shape")
        self.G = G
        self.d = d
        self.rows = rows
        self.homogeneous = homogeneous
        self.B = len(tag)
        self.length = d * self.B
        self.h = {q: len(basis(q, rows[q], d)) for q in PRIMES}
        self.factor = 4 if homogeneous else 1
        parts = sectors(tag)
        moved = np.asarray(moved, dtype=int)
        parts[moved] = 3
        kept = np.flatnonzero(parts != 3)
        candidates = np.r_[moved, np.setdiff1d(np.flatnonzero(parts == 3), moved)]
        self.local = {q: [] for q in PRIMES}
        self.counts = []
        cache = {}
        for j in range(d):
            k = tuple(
                self.B // 100 - len(G) - int(j < self.h[q]) - int(homogeneous and not j)
                for q in PRIMES
            )
            n = 3 if homogeneous and not j else 0
            if min(k) < 0 or len(candidates) < 2 * k[0] + 4 * k[1] + n:
                raise ValueError("insufficient reserve")
            if (k, n) not in cache:
                g3 = candidates[: 2 * k[0]].reshape(-1, 2)
                g5 = candidates[2 * k[0] : 2 * k[0] + 4 * k[1]].reshape(-1, 4)
                assigned = parts.copy()
                assigned[assigned == 3] = 1
                assigned[g5] = 2
                bonus = candidates[-3:] if n else np.empty(0, dtype=int)
                cache[k, n] = {
                    q: Local(q, G, assigned, kept, groups, bonus)
                    for q, groups in zip(PRIMES, (g3, g5), strict=True)
                }
            for q in PRIMES:
                self.local[q].append(cache[k, n][q])
            self.counts.append(k)
        for q in PRIMES:
            assert (
                self.h[q]
                + d * len(G)
                + int(homogeneous)
                + sum(len(b.groups) for b in self.local[q])
                == self.length // 100
            )

    def lift(self, old, index=0, rhs=None):
        rhs = {} if rhs is None else rhs
        if not 0 <= index < self.factor:
            raise ValueError("index")
        old = {q: self.solve(q, old[q], rhs.get(q)) for q in PRIMES}
        if np.any((old[3] == 0) & (old[5] == 0)):
            raise ValueError("noncover")
        options = anchors(old[3][0], old[5][0]) if self.homogeneous else [(1, 1)]
        assert len(options) == self.factor
        return {
            q: np.concatenate(
                [(u * b.U[0] + s * b.U[1]) % q for b, u in zip(self.local[q], old[q], strict=True)]
            )
            for q, s in zip(PRIMES, options[index], strict=True)
        }

    def read(self, words, rhs=None):
        rhs = {} if rhs is None else rhs
        W = {q: np.asarray(words[q], dtype=np.int64).reshape(self.d, self.B) for q in PRIMES}
        if np.any((W[3] == 0) & (W[5] == 0)):
            raise ValueError("hole")
        old = {}
        scalars = []
        for q in PRIMES:
            if np.any(W[q] < 0) or np.any(W[q] >= q):
                raise ValueError("not canonical")
            X = np.array([t.read(x) for t, x in zip(self.local[q], W[q], strict=True)])
            if np.any(X[:, 2:]) or len(set(X[:, 1])) != 1:
                raise ValueError("message or anchor mismatch")
            scalars.append(int(X[0, 1]))
            old[q] = self.solve(q, X[:, 0], rhs.get(q))
        rank = anchors(old[3][0], old[5][0]).index(tuple(scalars)) if self.homogeneous else 0
        reprint = self.lift(old, rank, rhs)
        if any(not np.array_equal(W[q].ravel(), reprint[q]) for q in PRIMES):
            raise ValueError("inconsistent expansion")
        return old, rank
