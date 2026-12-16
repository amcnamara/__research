"""Finite controls for a promise-free check of a noisy sampler.

Every underlying seed is concrete. In the small exact tests we enumerate
the census and threshold predicates directly. The larger list-recovery
test exercises the actual two-variable interpolation and root expansion,
not a scan of all possible messages. The constants are scaled down.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import numpy as np


def clipped(k, cells):
    """An excess occurrence has k earlier *different* seeds matching it."""
    count, excess = Counter(), []
    for j, cell in enumerate(cells):
        if count[cell] >= k:
            excess.append(j)
        count[cell] += 1
    top = Counter({key: min(n, k) for key, n in count.items()})
    assert sum(top.values()) + len(excess) == len(cells)
    return top, excess


def census():
    tested = 0
    for k in range(1, 5):
        for values in product(range(4), repeat=2*k):
            table, overflow = clipped(k, values)
            assert overflow == [j for j, x in enumerate(values)
                                if values[:j].count(x) >= k]
            seen = sum(table[a] for a in (0, 3))
            tv_twice = sum(abs(values.count(a) - k * (a in (0, 3))) for a in range(4))
            assert 2*seen + tv_twice == 4*k
            tested += 1
    print("census and graph overlap", tested)


def thin():
    # 3 physical random bits -> two address bits, one value bit.
    raw = [0, 0, 0, 2, 2, 5, 6, 7]
    good = (0, 2, 5, 7)
    best = Counter()
    # Restrict to an affine image of 2 seed bits.
    for a, b, c in product(range(8), repeat=3):
        small, _ = clipped(1, [raw[i] for i in (c, a^c, b^c, a^b^c)])
        best[sum(small[k] for k in good)] += 1
    assert sum(best.values()) == 512 and best[4] > 0
    print("thinned overlaps out of four", sorted(best.items()))


def shifts():
    # At a small coin length exhibit translations certifying small bad sets.
    # No independence between the tests on different labels is assumed.
    n = 8
    low = [m for m in range(1 << n) if m.bit_count() <= 2]
    high = [m for m in range(1 << n) if m.bit_count() >= 7]
    def certifies(m, move):
        return not any(all((m >> (i^j)) & 1 for j in move) for i in range(n))
    choices = list(product(range(n), repeat=3))
    assert all(any(certifies(m, c) for c in choices) for m in low)
    assert not any(certifies(m, c) for m in high for c in choices)
    # The same three translations work simultaneously for every low label.
    witness = next(c for c in choices if all(certifies(m, c) for m in low))
    print("shift tests", len(low), len(high), "joint witness", witness)


def independent():
    # The diagonal check must use independent random tapes. At a shared
    # seed a row and its echo can agree always without any dominant value.
    n = 8
    split = tuple(i % 2 for i in range(n))
    assert all(split[i] == split[i] for i in range(n))
    assert sum(x != y for x in split for y in split) == n*n//2
    outcomes = Counter()
    for ones in range(n+1):
        for blank in range(n-ones+1):
            data = [1]*ones + [0]*(n-ones-blank) + [None]*blank
            available = n-blank
            conflict = sum(x != y for x in data for y in data
                           if x is not None and y is not None)
            outcomes[(available*32 >= 31*n, 8*conflict < n*n)] += 1
            if available*32 >= 31*n and 8*conflict < n*n:
                assert max(ones, n-ones-blank)*4 > 3*n
    assert outcomes[(False, True)] > 0
    print("availability vs independent tests", sorted(outcomes.items()))


def field(bits, poly):
    n = 1 << bits
    mul = np.empty((n,n), dtype=np.int32)
    mul[0] = 0
    mul[1] = np.arange(n)
    for j in range(2, n):
        m = mul[j//2] * 2
        mul[j] = m ^ ((m >= n)*poly) ^ mul[j & 1]
    inv = (mul == 1).argmax(axis=1)
    assert all(inv[1:] != 0) and np.array_equal(mul, mul.T)
    return mul, inv


Q = 256
M, INV = field(8, 0x11b)
ALL = np.arange(Q)


def evaluate(coeff, x):
    out = 0
    for a in coeff[::-1]:
        out = M[out, x] ^ a
    return out


def relation(xs, ys, a, b):
    """Find a nonzero interpolation polynomial, indexed by [y,x]."""
    rows = len(xs)
    V = np.ones((rows, b+1, a+1), dtype=np.int32)
    for j in range(1, a+1):
        V[:,0,j] = M[V[:,0,j-1], xs]
    for j in range(1, b+1):
        V[:,j] = M[V[:,j-1], ys[:,None]]
    A = V.reshape((rows, -1))
    assert A.shape[1] > rows
    pivots = []
    for col in range(A.shape[1]):
        row = len(pivots)
        pos = np.flatnonzero(A[row:,col])
        if not pos.size:
            vec = np.zeros(A.shape[1], dtype=np.int32)
            vec[col] = 1
            vec[pivots] = A[:row,col]
            return vec.reshape((b+1, a+1))
        p = row + pos[0]
        A[[row, p]] = A[[p, row]]
        A[row] = M[INV[A[row,col]], A[row]]
        prev = A[:,col].copy()
        prev[row] = 0
        A[:,col:] ^= M[prev[:,None], A[row,None,col:]]
        pivots.append(col)
    raise AssertionError("missing free coefficient")


def roots(A, depth):
    """Enumerate formal-series prefixes of candidate roots."""
    if depth == 0:
        yield ()
        return
    A = A[:, np.flatnonzero(A.any(axis=0))[0]:]
    for z in np.flatnonzero(evaluate(A[:,0], ALL) == 0):
        # Substitute Y=z+X*W. Odd binomial coefficients are the submasks.
        h, w = A.shape
        B = np.zeros((h,w+h-1), dtype=np.int32)
        p = [1]
        for i in range(1, h):
            p.append(M[p[-1], z])
        for i, row in enumerate(A):
            for j in range(i+1):
                if j & i == j:
                    B[j,j:j+w] ^= M[row, p[i-j]]
        for tail in roots(B, depth-1):
            yield (int(z),) + tail


def candidates(xs, ys, degree, threshold, a, b):
    assert a + degree*b < threshold
    H = relation(xs, ys, a, b)
    def score(g):
        ok = evaluate(g, xs) == ys
        return len(set(xs[ok]))
    choices = [p for p in roots(H, degree+1) if score(p) >= threshold]
    assert len(choices) <= b
    return choices


def anchors():
    # The outputs are unordered. One half follow P, one half a decoy D.
    # 1 in 32 addresses is missing and another 1 in 32 is overfull.
    x, y = np.indices((Q,Q))
    P = x ^ M[y,11] ^ 91
    D = x ^ M[y,43] ^ 91
    supplied = np.where(x < 128, P, D)
    k = 4
    raw = [((i + (1 if i%32 == 0 else 0)), j,
            int(supplied[i + (1 if i%32 == 0 else 0),j]))
           for i,j in product(range(Q), repeat=2) for _ in range(k)]
    rng = Random(27)
    rng.shuffle(raw)
    count, extra = clipped(k, raw)
    assert len(extra)*32 == len(raw)
    overlap = Fraction(sum(n for (i,j,z), n in count.items() if z==P[i,j]),len(raw))
    assert Fraction(47,100) < overlap < Fraction(49,100)
    verdicts = Counter()
    recovered = 0
    for shared in (False, True):
        for rep in range(8):
            x0, y0, w0, w1 = [rng.randrange(Q) for _ in range(4)]
            ax, ay = rng.randrange(Q), (0 if shared else rng.randrange(1,Q))
            # Interpolate the random curve at t=0 and the anchor at t=1.
            u = evaluate([x0, ax^x0^w0, w0], ALL)
            v = evaluate([y0, ay^y0^w1, w1], ALL)
            assert (u[1],v[1]) == (ax,ay)
            ids = [i for i in range(2,Q) if u[i]%32]
            for i in ids:
                assert count[u[i],v[i], supplied[u[i],v[i]]] == k
            # Suppress ten more occupied positions of our choice.
            altered = sorted(ids, key=lambda i: u[i])[:10]
            keep = np.array([i for i in ids if i not in altered])
            selected = candidates(keep, supplied[u[keep],v[keep]], 2, 57, 33, 10)
            live = [p for p in selected if evaluate(p,1) == P[ax,ay]]
            assert len(selected) == 2 and len(live) == (2 if shared else 1)
            if not shared:
                assert live[0][0] == P[x0,y0]
                recovered += 1
            verdicts[len(live)] += 1
    print("actual TV", 1-overlap, "excess", len(extra), "anchor survivors", sorted(verdicts.items()))
    assert recovered == 8


if __name__ == "__main__":
    census()
    thin()
    shifts()
    independent()
    anchors()
