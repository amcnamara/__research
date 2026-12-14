"""Count all old assignments, all additions and every scalar exception."""

from collections import Counter
from itertools import product

import numpy as np
from a_unique_cover_after_deterministic_expansion import (
    PRIMES,
    Unique,
    anchors,
    pilot,
    sectors,
)
from check_regular_covers_on_three_demand_sectors import check_rows
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support


def sector_test(G, t):
    parts = sectors(t)
    assert list(np.bincount(parts)) == [328, 37, 97, 38]
    mins = [len(t)] * 3
    hits = 0
    for msg in product(range(15), repeat=2):
        if not any(msg):
            continue
        a = any(x % 3 for x in msg)
        b = any(x % 5 for x in msg)
        sec = 0 if a and b else 1 if a else 2
        q = [15, 3, 5][sec]
        y = np.array(msg) @ G[:, parts == sec] % q
        mins[sec] = min(mins[sec], int(np.bincount(y, minlength=q).min()))
        hits += 1
    assert mins == [7, 4, 11] and hits == 224
    print("exhausted", hits, "added messages, simultaneous target minima", mins)


def words(u, q):
    b = u.local[q][0]
    for x in range(q):
        for s in range(q) if u.homogeneous else (1,):
            state = (x * b.U[0] + s * b.U[1]) % q
            for v in product(range(q), repeat=len(b.groups)):
                z = state.copy()
                z[b.groups] = (z[b.groups] + np.array(v)[:, None] * np.arange(1, q)) % q
                yield x, s, z


def reduced(G, t, moved):
    sector_test(G, t)
    for homogeneous in (True, False):
        u = Unique(G, t, moved, {q: [] for q in PRIMES}, 1, homogeneous=homogeneous)
        out = Counter()
        active = 0
        seen = set()
        for (x, s, l), (y, b, r) in product(words(u, 3), words(u, 5)):
            active += 1
            if np.any((l == 0) & (r == 0)):
                continue
            out[x, y] += 1
            z = {3: l, 5: r}
            old, index = u.read(z)
            assert (int(old[3][0]), int(old[5][0])) == (x, y)
            assert (x, y, index) not in seen
            seen.add((x, y, index))
            check_rows(u, z)
            if homogeneous:
                assert (s, b) in anchors(x, y)
        assert active == 3375
        assert out == Counter({(j % 3, j % 5): 4 if homogeneous else 1 for j in range(1, 15)})
        print("homogeneous", homogeneous, "survivors", sum(out.values()), "among", active)
        # Drop each bonus test, or all three, retaining their values
        # elsewhere. A tautological position would have the same effect.
    z = [
        (x, y, s, t)
        for x, y, s, t in product(range(3), range(5), range(1, 3), range(1, 5))
        if x or y
    ]
    for skip in (0, 1, 2, 3):

        def good(x, y, s, t, skip=skip):
            return all(
                j == skip or v
                for j, v in enumerate([(t - y) % 5, (t - 2 * y) % 5, (s - x) % 3 or y])
            )

        c = Counter((x, y) for x, y, s, t in z if good(x, y, s, t))
        assert (min(c.values()), max(c.values())) == [(4, 6), (4, 6), (4, 8), (4, 4)][skip]
        print("omit", skip, Counter(c.values()))


def force(G, t, moved):
    # All private coefficients in a genuine unamplified-source lift.
    # Removing one multiplication from the generator, not from the
    # checks, creates a second cover with the same old values.
    u = Unique(G, t, moved, {q: [] for q in PRIMES}, 1, homogeneous=False)
    w = u.lift({3: [2], 5: [3]})
    n = 0
    for q in PRIMES:
        b = u.local[q][0]
        other = w[8 - q]
        for g in b.groups:
            assert np.all(w[q][g] == 1) and np.all(other[g] == 0)
            for j in range(1, q):
                effect = j * np.arange(1, q) % q
                assert np.count_nonzero((1 + effect) % q == 0) == 1
                omit = int(np.flatnonzero((1 + effect) % q == 0)[0])
                effect[omit] = 0
                assert np.all((1 + effect) % q != 0)
                assert np.any(effect)
                n += 1
    assert n == 1908
    print("different lost multipliers", n)


def scaled():
    G, t, moved = pilot(32600)
    parts = sectors(t)
    assert list(np.bincount(parts)) == [21732, 2174, 6521, 2173]
    assert list(np.bincount(parts[list(moved)])) == [32, 1, 1, 1]
    assert len(moved) == 35
    force(G, t, moved)
    for q in PRIMES:
        A = Unique(G, t, moved, {q: [[1, 1]], 8 - q: []}, 2, homogeneous=True)
        assert A.length == 65200 and A.h[q] == 1
        for j in range(4):
            w = A.lift({q: [1, q - 1], 8 - q: [0, 2]}, j)
            check_rows(A, w)
            _, r = A.read(w)
            assert j == r
        for r in PRIMES:
            for block in A.local[r]:
                zero = set(np.flatnonzero(~(G % r).any(axis=0)))
                assert zero <= set(block.groups.ravel())
                # Weight-two check from identical unaffected signatures.
                cols = set()
                for k in set(block.test) - set(block.extra):
                    signature = tuple(block.U[:, k])
                    if signature in cols:
                        break
                    cols.add(signature)
                else:
                    raise AssertionError("weight two")
        print("full two-block rank", 99 * A.length // 100, "homogeneous counts", A.counts)
    p = Support.small(3)
    A = Unique(G, t, moved, p.blank.left, 50, homogeneous=False)
    for mask, x in ((251, (0, 1, 0)), (223, (1, 0, 1))):
        old = p.unamplified(mask, x, 2, x[2], fixed=x[:2])
        rhs = {q: p.input(mask).right(q, 2, x[2], fixed=x[:2]) for q in PRIMES}
        z = {q: [v % q for v in old] for q in PRIMES}
        w = A.lift(z, 0, rhs)
        got, index = A.read(w, rhs)
        assert index == 0 and all(list(got[q]) == z[q] for q in PRIMES)
        assert all(np.all((w[q] != 0) | (w[8 - q] != 0)) for q in PRIMES)
        for q in PRIMES:
            rows = A.checks(q, rhs[q])
            for j in range(47):
                h, y = next(rows)
                assert sum(int(w[q][i]) * a for i, a in h.items()) % q == y == rhs[q][j]
        print("mask", mask, "rank", 99 * A.length // 100, "unique rank", index)


if __name__ == "__main__":
    reduced(*pilot(500))
    scaled()
