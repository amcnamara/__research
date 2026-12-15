"""Formal polynomial calculus over F3 on cycles of ordered strips.

The cap counts formal products, including squares and cubes. No truth
table is used as a source of equations. The last test separately calls
the signed reader to check genuine controls in both layouts.
"""

from itertools import combinations_with_replacement as cwr
from itertools import pairwise

import numpy as np
from carrying_a_forbidden_ternary_option_through_a_cycle import linear, pivot
from checking_a_cycle_of_locally_complete_ternary_strips import (
    A,
    B,
    joint_check,
    read,
    sample,
    template,
)
from deriving_the_last_option_in_a_minimal_ternary_list import check
from keeping_the_first_ternary_reading_without_the_second_pin import masks, quadratic
from ternary_cubic_closure_after_the_signed_choice_totals import Closure, packedadd


def monomials(n, cap):
    return [t for k in range(cap + 1) for t in cwr(range(n), k)]


def move(p, X):
    # Each use is a permutation or an injection of monomial coordinates.
    def one(w):
        s = 0
        while w:
            k = w & -w
            s |= X[k.bit_length() - 1]
            w ^= k
        return s

    return one(p[0]), one(p[1])


class Space:
    """Rows through the cap, in order of increasing formal degree."""

    def __init__(self, n, cap=3):
        self.cap = cap
        self.n = n
        self.M = monomials(n, self.cap)
        self.idx = {m: i for i, m in enumerate(self.M)}
        self.low = self.idx[(0,) * cap]
        self.mul = [
            tuple(1 << self.idx[tuple(sorted(m + (i,)))] for i in range(n))
            for m in self.M[: self.low]
        ]
        self.e = np.eye(n + 1, dtype=int)
        self.c = self.e[-1]
        self.B = {}
        self.Q = []
        for i in range(n):
            self.add((1 << self.idx[i, i, i], 1 << self.idx[i,]))

    def add(self, p):
        k, p = pivot(self.B, p)
        if k:
            self.B[k] = p
            if k <= self.low:
                self.Q.append(p)

    def step(self, x, y, s, u, v, d, p, q):
        c = self.c
        t = s + (u + v + d) * c + p - q
        self.add(quadratic(x + u * c - p, x + y + u * c + p))
        self.add(quadratic(s + x + y + (v - u - d) * c - p, t - y - q))
        return t % 3

    def close(self):
        # Each low pivot may be multiplied. New low pivots join this queue.
        for p in self.Q:
            moved = []
            for w in p:
                parts = [0] * self.n
                while w:
                    k = w & -w
                    parts = [a | b for a, b in zip(parts, self.mul[k.bit_length() - 1])]
                    w ^= k
                moved.append(parts)
            for q in zip(*moved):
                self.add(q)
        return self

    def condense(self, n):
        # Eliminate monomials involving any discarded variable first.
        M = sorted(self.M, key=lambda m: any(i >= n for i in m))
        assert M[: len(monomials(n, self.cap))] == monomials(n, self.cap)
        loc = {m: i for i, m in enumerate(M)}
        X = [1 << loc[m] for m in self.M]
        B = linear(move(p, X) for p in self.B.values())
        return [v for k, v in B.items() if k <= len(monomials(n, self.cap))]

    def take(self, Z, ids):
        assert len(ids) == len(set(ids))
        X = [
            1 << self.idx[tuple(sorted(ids[i] for i in m))]
            for m in monomials(len(ids), self.cap)
        ]
        for p in Z:
            self.add(move(p, X))

    def has(self, u):
        return pivot(self.B, masks(np.roll(u % 3, 1)))[0] == 0


def pair(normal, Z=None):
    # t,x,y are flux, initial lower and final lower
    P = Space(4 + int(Z is not None))
    if Z is not None:
        P.take(Z, [0, 1, 4])
    order = [1 if Z is None else 4, 3, 2]
    for a, b in pairwise(order):
        P.step(P.e[a], P.e[b], P.e[0], *((1, 2, 0) if normal else (1, 0, 2)), 0, 0)
    return P.close().condense(3)


def core(normal, Z=None, free=True, cap=3, moment=False):
    # slots 0,1,2 are x,y,z where z is the uncovered request at column 3.
    P = Space(11 + int(Z is not None) + int(moment), cap)
    I = P.e
    c = P.c
    x, y = I[:2]
    z = I[2] if free else c * 0
    if moment:
        # The upper horizontal arriving at column 0 of the first ordinary
        # strip, before the shift. The only extra definition is its square.
        assert normal and Z is None
        v = I[3] - I[4]
        P.add(packedadd(quadratic(v, v), masks(np.roll((-I[11]) % 3, 1))))
    H = A if normal else B
    # base path from exit of any repeating segment to its entrance
    order = list(range(7)) if normal else [6, *range(6)]
    seq = [4, 5, 6, 7, 8, 9, 10, 11 if Z is not None else 4]
    p = [0 * c for _ in H]
    q = p.copy()
    delay = 1 if normal else 2
    p[delay] = x
    p[delay + 1] = -x - z * int(normal)
    if normal:
        p[delay + 3] = z
    q[0] = y
    q[1] = -y - z * int(not normal)
    if not normal:
        q[3] = z
    s = I[3]
    for j, a, b in zip(order, seq, seq[1:]):
        s = P.step(I[a], I[b], s, *H[j], p[j], q[j])
    assert not ((s - I[3]) % 3).any()
    if Z is not None:
        P.take(Z, [3, 11, 4])
    P.close()
    return P


def transfer():
    pieces = []
    for normal in (False, True):
        first = pair(normal)
        second = pair(normal, first)
        third = pair(normal, second)
        ranks = tuple(map(len, (first, second, third)))
        assert ranks == ((10, 10, 10) if normal else (9, 13, 13))
        assert len(linear(first + second)) == len(second) == len(linear(second + third))
        print("two-column iteration", normal, ranks)
        pieces.append(first)
        # The first space can therefore be reused for any positive
        # number of pairs. Both the 7-column ring and the projected one
        # supply the entire zero-request translation before fixing x.
        for Z in (None, first):
            P = core(normal, Z, False)
            assert P.has(P.e[0] - P.e[1] - int(not normal) * P.c)
            print("translation", normal, Z is not None, len(P.B))
    for (U, V), cap, moment in (
        (pieces, 3, False),
        ((None, None), 3, True),
        ((None, None), 4, False),
    ):
        P = core(False, U, cap=cap)
        G = P.condense(3)
        Q = core(True, V, cap=cap, moment=moment)
        old = len(Q.B)
        # All intervening ordinary strips preserve their first trit.
        Q.take(G, [1, 0, 2])
        Q.close()
        print(
            "deduce",
            U is not None,
            cap,
            moment,
            len(G),
            old,
            len(Q.B),
            Q.has(Q.e[2] + Q.c),
        )
        assert Q.has(Q.e[2] + Q.c)


def strip(normal, L, H, x, y, z):
    # Uncompressed product list, in column order, for an independent check.
    c = H[-1]
    pos = [c * 0] * L
    pos[0] = x
    pos[1] = -x - z * int(normal)
    pos[3] = z * int(normal)
    out = [c * 0] * L
    out[0] = y
    out[1] = -y - z * (1 - int(normal))
    out[3] = z * (1 - int(normal))
    s = H[L]
    Q = []
    for j, (u, v, d) in enumerate(template(normal, L)):
        p = pos[(j - 1 - int(not normal)) % L]
        q = out[j]
        X = H[j]
        a = H[(j - 1) % L]
        t = s + (u + v + d) * c + p - q
        Q.extend(
            [
                (a + u * c - p, a + X + u * c + p, 0),
                (s + a + X + (v - u - d) * c - p, t - X - q, 0),
            ]
        )
        s = t
    assert not ((s - H[L]) % 3).any()
    return Q


def joint(shift):
    L = 7
    I = np.eye(20, dtype=int)
    R = []
    for j in (0, 1):
        H = I[j * (L + 1) : (j + 1) * (L + 1)]
        H = np.concatenate([H, I[-1][None, :]])
        Q = strip(j, L, H, I[16 + j], I[17 - j], I[18])
        R.extend(Q)
    if shift is not None:
        R.append((I[18] - shift * I[-1], I[-1], 0))
    P = Closure(19, 3, R, field=True)
    goal = masks(np.roll((I[18] + I[-1]) % 3, 1))
    print("joint 19-variable closure", shift, P.summary())
    if shift is None:
        assert P.summary() == (
            1540,
            [47, 579, 597, 661, 866, 1083, 1176, 1228, 1237, 1246],
            False,
        )
        assert P.reduced(goal) != (0, 0)
    else:
        assert P.summary()[2]


def section():
    # For each extra ordinary strip at L=7, the list of incoming
    # horizontal pairs below is affine in the first boundary trit x.
    # All products vanish as polynomials, not just on a selected x.
    x, c = np.eye(2, dtype=int)
    lower = [c, c + x, x, c, 0 * c, 2 * c, 0 * c]
    upper = [c, x, 0 * c, 2 * c, 0 * c, 0 * c, c]
    H = lower[1:] + [lower[0], lower[0] + upper[0], c]
    for a, b, t in strip(True, 7, H, x, x, c * 0):
        assert t == 0 and quadratic(a, b) == (0, 0)
    s = lower[0] + upper[0]
    for i, (u, v, d) in enumerate(A):
        assert not ((s - lower[i] - upper[i]) % 3).any()
        s = s + (u + v + d) * c + (-1 if i in (0, 1, 2) else 0) * x
    assert not ((s - lower[0] - upper[0]) % 3).any()
    print("affine section verified for all additional strips")


def rows(norm, L, z):
    # Translate the two cells by minus their fixed vertical readings.
    q = [0] * L
    p = q.copy()
    if norm:
        p[2] = -z
        p[4] = z
    else:
        q[1] = -z
        q[3] = z
    return [
        ((u + p[i - 1] - p[i]) % 3, (v + q[i - 1] - q[i]) % 3, (d + p[i] - q[i]) % 3)
        for i, (u, v, d) in enumerate(template(norm, L))
    ]


def lower():
    # Test all short wraps plus a full constant four-column window.
    # Record each initial cumulative shift, too.
    def windows(R):
        shifts = [0]
        for row in R:
            shifts.append((shifts[-1] + sum(row)) % 3)
        assert not shifts[-1]
        return {
            (shifts[i], tuple(R[(i + j) % len(R)] for j in range(4)))
            for i in range(len(R))
        }

    for normal in (False, True):
        for z in (0, 1):
            print("translated strip", normal, z)
            for L in (7, 9, 11, 13):
                R = rows(normal, L, z)
                check(R)
            assert windows(rows(normal, 11, z)) == windows(rows(normal, 13, z))


def signed():
    for m, L in ((2, 7), (9, 7), (11, 9), (17, 15)):
        for seed in (37, 38):
            C, H, G = sample(m, L, seed)
            assert len(C) == 180 * m * L and len(H) == m * (L - 2) - 1
            for t, g in enumerate(G):
                W = read(C, H + [g], log := [])
                assert log[-1] == ("strips", 2 * m - 1, m, L, 2 * m - 2, 2)
                if t == 2:
                    assert W
                    joint_check(C, H + [g], W)
                else:
                    assert W is False
            print("signed exclusion/exclusion/hit", len(C), len(H), G, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for h in (None, 0, 1):
        joint(h)
    section()
    lower()
    transfer()
    signed()
