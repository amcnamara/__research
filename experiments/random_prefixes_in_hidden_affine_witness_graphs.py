"""Exact controls for singleton isolation and a forced mask on hidden affine slices.

The descriptions in the small hybrid are literal tables. The regional computation
does not have the source or witness of a slot with a prescribed opposite tag.
"""

from fractions import Fraction as F
from math import lcm
from random import Random


def weight(d, j, force=False):
    return 1 + int(j == d) + int(force and j == 0)


def charges(d):
    """Tables for sets of tags. At d=4 there are 65536 subsets."""
    scale = lcm(*range(1, (1 << d) + 1))
    single = [0, 2]
    recip = [0, 2 * scale]
    for j in range(d):
        a, b = single, recip
        single = []
        recip = []
        for h in range(len(a)):
            for l in range(len(a)):
                n = h.bit_count() + l.bit_count()
                single.append(((1 << (j + 1)) if n == 1 else 0) + a[h] + a[l])
                recip.append(((scale << (j + 1)) // n if n else 0) + b[h] + b[l])
    values = set()
    for t in range(len(single)):
        f = recip[t] + ((scale << d) // t.bit_count() if t else 0)
        assert single[t] <= 2 << d and f <= (3 * scale) << d
        if f == (3 * scale) << d:
            values.add(t.bit_count())
    assert max(single) == 2 << d
    assert values == {1 << i for i in range(d + 1)}
    return len(single)


def parity(x):
    return x.bit_count() & 1


def linrank(xs):
    basis = {}
    for v in xs:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


def force_den(t):
    if not t:
        return 0
    return 1 << linrank(u ^ t[0] for u in t)


def prefix(d, j, a):
    return range(a << (d - j), (a + 1) << (d - j))


def profile(d, T, force):
    out = []
    for j in range(d + 1):
        s = F(0)
        for a in range(1 << j):
            t = [x for x in prefix(d, j, a) if x in T]
            if force:
                if t:
                    s += F(1, force_den(t))
            else:
                s += len(t) == 1
        out.append(s / (1 << j))
    return out


def minimax():
    for d in range(1, 301):
        # Constant row and column guarantees for 2^r-point sharp examples.
        for force in (False, True):
            c = 2 + int(force)
            w = [weight(d, i, force) for i in range(d + 1)]
            assert sum(w) == d + c
            for r in range(d + 1):
                if force:
                    # Column and row kernels coincide. Geometric finite tails.
                    mass = (
                        (1 << d)
                        - (1 << (d - r))
                        + (1 << d)
                        - (1 << r)
                        + (1 << d)
                        + (1 << r)
                        + (1 << (d - r))
                    )
                    assert mass == 3 << d
                else:
                    # Transpose uses the reversed weights.
                    assert (1 << (d + 1)) - (1 << (r + 1)) + 2 * (1 << r) == 2 << d
    for d in range(1, 11):
        for force in (False, True):
            c = 2 + int(force)
            dual = [F() for _ in range(d + 1)]
            for r in range(d + 1):
                T = {i << (d - r) for i in range(1 << r)}
                u = profile(d, T, force)
                assert sum(weight(d, i, force) * x for i, x in enumerate(u)) == c
                for i in range(d + 1):
                    expected = F(1, 1 << abs(i - r)) if force or i >= r else 0
                    assert u[i] == expected
                    dual[i] += u[i] * weight(d, d - r, force)
            assert all(x == c for x in dual)
    d = 10
    T = {0} | {1 << j for j in range(d)}
    # The old first-one flag cells, including the all-zero tag.
    assert all(sum(a.bit_length() == j for a in T) == 1 for j in range(d + 1))
    score = sum(x * weight(d, j) for j, x in enumerate(profile(d, T, False))) / (d + 2)
    print("flag trap", len(T), 1, score, "bound", F(2, d + 2))


def solve(rows, k):
    """0, 1 with point, or 2 meaning at least two solutions."""
    pivots = {}
    for mask, b in rows:
        while mask and mask.bit_length() in pivots:
            a, c = pivots[mask.bit_length()]
            mask ^= a
            b ^= c
        if mask:
            pivots[mask.bit_length()] = mask, b
        elif b:
            return 0, None
    if len(pivots) < k:
        return 2, None
    x = 0
    for i in sorted(pivots):
        a, c = pivots[i]
        x |= (c ^ parity(x & a)) << (i - 1)
    return 1, x


def write_graph(t, d, q, W):
    x = t
    for i in range(d):
        x |= W[i, (t >> (d - 1 - i)) & 1] << (d + i * q)
    return x


def outside(W, d, j, a):
    return {
        (i, b): w for (i, b), w in W.items() if i >= j or b == ((a >> (j - 1 - i)) & 1)
    }


def slice_test(Fs, W, d, q, j, a):
    # There is no reference to one excluded entry for each fixed tag bit.
    assert len(W) == 2 * d - j
    n = d * (q + 1)
    E = []
    for i in range(d):
        y = 1 << (d - 1 - i)
        if i < j:
            b = (a >> (j - 1 - i)) & 1
            E.append((y, b))
            left = W[i, b]
            diff = 0
        else:
            left = W[i, 0]
            diff = left ^ W[i, 1]
        for x in range(q):
            E.append(
                ((1 << (d + i * q + x)) ^ (y if diff >> x & 1 else 0), left >> x & 1)
            )
    points = set()
    for f in Fs:
        count, p = solve(E + f, n)
        if count == 2:
            return False
        if count:
            points.add(p)
    return len(points) == 1


def accepts(x, Fs):
    return any(all(parity(m & x) == c for m, c in f) for f in Fs)


def slices():
    rng = Random(1799)
    tally = hits = 0
    for d in (2, 3, 4, 5):
        q = 3
        n = d * (q + 1)
        for trial in range(40):
            W = {(i, b): rng.randrange(1 << q) for i in range(d) for b in (0, 1)}
            Fs = [
                [
                    (rng.getrandbits(n), rng.randrange(2))
                    for _ in range(rng.randrange(1, 2 * d + 2))
                ]
                for _ in range(trial % 10)
            ]
            if Fs and trial % 2:
                Fs += [Fs[0]] * (trial + 1)
            T = {t for t in range(1 << d) if accepts(write_graph(t, d, q, W), Fs)}
            weighted = F()
            for j in range(d + 1):
                for a in range(1 << j):
                    U = outside(W, d, j, a)
                    test = slice_test(Fs, U, d, q, j, a)
                    expected = [t for t in prefix(d, j, a) if t in T]
                    assert test == (len(expected) == 1)
                    assert all(
                        write_graph(t, d, q, U) == write_graph(t, d, q, W)
                        for t in prefix(d, j, a)
                    )
                    tally += 1
                    hits += test
                    if test:
                        weighted += F(weight(d, j), 1 << j)
            assert weighted <= 2
    print("union slices", tally, "singletons", hits)


def hybrid():
    # Toy filter reads all source tables and reacts only at two or more NO slots.
    # It returns a point by prescribing just t.
    d, q = 5, 3
    E = {(i, b): 1 << ((5 * i + b) % 8) for i in range(d) for b in (0, 1)}
    assert all(v.bit_count() == 1 for v in E.values())
    W = {i: v.bit_length() - 1 for i, v in E.items()}
    scores = [F() for _ in range(d + 1)]
    total = 0
    for j in range(d + 1):
        for a in range(1 << j):
            U = outside(W, d, j, a)
            absent = sorted(W.keys() - U.keys())
            prog = E.copy()
            for h in range(d + 1):
                if 0 < h <= j:
                    prog[absent[h - 1]] = 0
                t = 0
                if sum(not v for v in prog.values()) >= 2:
                    t = sum((not prog[i, 0]) << (d - 1 - i) for i in range(d))
                fs = [[(1 << i, t >> i & 1) for i in range(d)]]
                hit = slice_test(fs, U, d, q, j, a)
                scores[h] += F(hit * weight(d, j), (d + 2) << j)
                if h >= j:
                    assert all(prog[i, b] >> (W[i, b]) & 1 for i, b in U)
                    assert hit == (t in prefix(d, j, a))
                total += 1
    assert scores[:2] == [F(2, d + 2)] * 2
    assert scores[-1] - scores[0] > 0
    print("prefix replacements", total, " / ".join(map(str, scores)))


if __name__ == "__main__":
    print("trees", sum(charges(d) for d in range(5)))
    minimax()
    slices()
    hybrid()
