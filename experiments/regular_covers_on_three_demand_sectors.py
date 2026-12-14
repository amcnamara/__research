"""A product of affine or homogeneous pairs with exactly equal cover fibers.

The public equations are sparse. Old rows come first in their original order.
Tag 0 carries the old value, tag 1 the ternary scalar, tag 2 the quinary one.
Both fields use the same physical positions.
"""

from dataclasses import dataclass
from math import prod

import numpy as np
from deterministic_common_zeros_from_irreducible_quadratics import (
    evaluation,
    independent,
    sizes,
    trace_points,
)
from joint_cover_on_reindexed_demand_checks import basis
from normalized_demand_rows_with_one_private_multiplier import inverse

PRIMES = 3, 5


def production(d, c=1):
    Q, B, _ = sizes(d, c)
    A = trace_points(Q)
    used = set(A)
    tag = next(i for i in range(Q) if i not in used)
    T = evaluation(Q, (*A, tag))[-1]
    assert T.shape[1] == B
    return T[:-1], T[-1] % 3


def scaled():
    T = evaluation(256, range(8))[-1][:, :32600]
    # Move columns invisible to either prime behind the free variations.
    z = ~(T[:-1] % 3).any(axis=0) | ~(T[:-1] % 5).any(axis=0)
    assert z.sum() == 35
    T = T[:, np.argsort(~z, kind="stable")]
    return T[:-1], T[-1] % 3


@dataclass
class Decoder:
    q: int
    table: np.ndarray
    piv: np.ndarray
    inv: np.ndarray
    prediction: np.ndarray
    private: np.ndarray

    @staticmethod
    def make(q, G, tags, shared, extra):
        free = np.zeros(len(tags), dtype=bool)
        free[:shared] = True
        if extra is not None:
            free[extra] = True
        tail = np.flatnonzero(~free)
        U = np.vstack((tags == 0, tags == (1 if q == 3 else 2), G)) % q
        piv = tail[independent(q, U[:, tail], 0)]
        V = inverse(q, U[:, piv])
        free[piv] = True
        return Decoder(q, U, piv, V, V @ U % q, np.flatnonzero(~free))

    def coefficient(self, j):
        return {int(i): int(x) for i, x in zip(self.piv, self.inv[:, j], strict=True) if x}

    def checks(self):
        for j in self.private:
            r = {
                int(i): int(-x) % self.q
                for i, x in zip(self.piv, self.prediction[:, j], strict=True)
                if x
            }
            r[int(j)] = 1
            yield r

    def read(self, x):
        pivots = x[self.piv]
        if np.any((x[self.private] - pivots @ self.prediction[:, self.private]) % self.q):
            raise ValueError("wrong local row")
        return pivots @ self.inv % self.q


@dataclass(frozen=True)
class Free:
    paired: int
    extra: int | None
    arm: int | None


class Regular:
    def __init__(self, G, tags, rows, d, *, homogeneous):
        if len(tags) != G.shape[1] or len(tags) % 100 or d < 1 or not set(tags) <= set(range(3)):
            raise ValueError("length or tag mismatch")
        self.G, self.tags, self.d, self.homogeneous = G, tags, d, homogeneous
        self.B = len(tags)
        self.length = d * self.B
        self.h = {q: len(basis(q, rows[q], d)) for q in PRIMES}
        self.rows = rows
        self.local = {q: [] for q in PRIMES}
        self.reserve = []
        cache = {}
        for j in range(d):
            counts = {
                q: self.B // 100 - len(G) - int(j < self.h[q]) - int(homogeneous and j == 0)
                for q in PRIMES
            }
            a = min(counts.values())
            if a < 0:
                raise ValueError("insufficient width")
            arm = next((q for q in PRIMES if counts[q] > a), None)
            extra = None
            if arm is not None:
                extra = a + int(np.flatnonzero(tags[a:] == (2 if arm == 3 else 1))[0])
            self.reserve.append(Free(a, extra, arm))
            for q in PRIMES:
                key = q, a, extra if arm == q else None
                if key not in cache:
                    cache[key] = Decoder.make(q, G, tags, *key[1:])
                self.local[q].append(cache[key])
        self.paired = sum(b.paired for b in self.reserve)
        self.factor = (
            (8 if homogeneous else 1) * 14**self.paired * prod(r.arm for r in self.reserve if r.arm)
        )
        for q in PRIMES:
            assert (
                self.h[q]
                + d * len(G)
                + self.paired
                + sum(r.arm == q for r in self.reserve)
                + int(homogeneous)
                == self.length // 100
            )

    def targets(self, q, rhs=None):
        if rhs is None:
            rhs = [0] * len(self.rows[q])
        if len(rhs) != len(self.rows[q]) or self.homogeneous and any(a % q for a in rhs):
            raise ValueError("wrong old target")
        return tuple(int(a) % q for a in rhs)

    def checks(self, q, rhs=None):
        """Stream the actual numbered matrix and its target."""
        for row, b in zip(self.rows[q], self.targets(q, rhs), strict=True):
            check = {}
            for j, (x, dec) in enumerate(zip(row, self.local[q], strict=True)):
                if x % q:
                    for i, y in dec.coefficient(0).items():
                        check[j * self.B + i] = int(x * y) % q
            yield check, b
        for j, dec in enumerate(self.local[q]):
            if not self.homogeneous or j:
                r = {j * self.B + i: a for i, a in dec.coefficient(1).items()}
                if self.homogeneous:
                    r.update({i: -a % q for i, a in self.local[q][0].coefficient(1).items()})
                yield r, 0 if self.homogeneous else 1
            for row in dec.checks():
                yield {j * self.B + i: a for i, a in row.items()}, 0

    def solve(self, q, w, rhs=None):
        w = np.asarray(w, dtype=np.int64)
        if len(w) != self.d or np.any(w < 0) or np.any(w >= q):
            raise ValueError("not canonical")
        for r, b in zip(self.rows[q], self.targets(q, rhs), strict=True):
            if (sum(int(x) * int(y) for x, y in zip(r, w, strict=True)) - b) % q:
                raise ValueError("old equations fail")
        return w

    def lift(self, old, index, rhs=None):
        """Exact rank order on one fiber, including both anchor scalars."""
        if not 0 <= index < self.factor:
            raise ValueError("rank out of range")
        rhs = {} if rhs is None else rhs
        old = {q: self.solve(q, old[q], rhs.get(q)) for q in PRIMES}
        if np.any((old[3] == 0) & (old[5] == 0)):
            raise ValueError("old hole")
        words = {}
        for q in PRIMES:
            data = old[q][:, None] * (self.tags == 0)
            digit = 0
            if self.homogeneous:
                index, digit = divmod(index, q - 1)
            words[q] = data + (1 + digit) * (self.tags == (1 if q == 3 else 2))
        for j, r in enumerate(self.reserve):
            for i in range(r.paired):
                index, digit = divmod(index, 14)
                for q in PRIMES:
                    words[q][j, i] = (digit + 1) % q
            if r.arm:
                index, digit = divmod(index, r.arm)
                words[r.arm][j, r.extra] = digit
        assert index == 0
        return {q: w.ravel() for q, w in words.items()}

    def read(self, words, rhs=None):
        """Inverse projection and rank. Reject a non-cover or an invalid word."""
        rhs = {} if rhs is None else rhs
        W = {q: np.asarray(words[q], dtype=np.int64).reshape(self.d, self.B) for q in PRIMES}
        old = {}
        digits = []
        if np.any((W[3] == 0) & (W[5] == 0)):
            raise ValueError("hole")
        for q in PRIMES:
            if np.any(W[q] < 0) or np.any(W[q] >= q):
                raise ValueError("not canonical")
            coef = np.array([a.read(x) for a, x in zip(self.local[q], W[q], strict=True)])
            if np.any(coef[:, 2:]) or len(set(coef[:, 1])) != 1:
                raise ValueError("nonconstant on a cover")
            s = int(coef[0, 1])
            if not s or not self.homogeneous and s != 1:
                raise ValueError("scalar")
            if self.homogeneous:
                digits.append((s - 1, q - 1))
            old[q] = self.solve(q, coef[:, 0], rhs.get(q))
        if np.any((old[3] == 0) & (old[5] == 0)):
            raise ValueError("old hole on cover")
        for j, r in enumerate(self.reserve):
            for i in range(r.paired):
                w = (10 * int(W[3][j, i]) + 6 * int(W[5][j, i])) % 15
                digits.append((w - 1, 14))
            if r.arm:
                digits.append((int(W[r.arm][j, r.extra]), r.arm))
        index = 0
        for a, b in reversed(digits):
            index = index * b + a
        return old, index
