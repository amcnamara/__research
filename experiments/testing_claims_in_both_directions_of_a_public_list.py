"""Aggregate losses on two opposed lists of actual public claims.

Disclosure of the whole signed input and arbitrary deterministic prepass
are allowed. The small direct reader maximizes the word on the conjunction
it receives and tries neither an estimate of the answer nor an oracle.
"""
from collections import Counter
from itertools import product
from math import isqrt

import numpy as np

from checking_prior_witness_corrections_on_the_signed_rows import HashBody, fixture
from restarting_the_signed_search_from_a_deleted_prefix import ballot, certify, genuine, nested, satisfies


def sign(x):
    return np.where(x >= 0, 1, -1)


def check(A, L, R, miss_left=(), miss_right=()):
    """One word per row and per column. Bit values are +1 and -1."""
    k, n = A.shape
    assert L.shape == (k, n) and R.shape == (n, k)
    assert all(np.all(abs(q) == 1) for q in (A, L, R))
    u, v = sign((A*L).sum(axis=1)), sign(-(A.T*R).sum(axis=1))
    # Conservative disposition of an actual miss.
    u[list(miss_left)] = 1
    v[list(miss_right)] = 1
    wrong_l = L != v
    wrong_r = R != u
    wrong_l[list(miss_left)] = False
    wrong_r[list(miss_right)] = False
    misses = n*len(miss_left)+k*len(miss_right)
    lo, ro = u*(A @ v), -v*(A.T @ u)
    margins = int(abs(lo).sum() + abs(ro).sum())
    left, right = int(wrong_l.sum()), int(wrong_r.sum())
    assert margins <= 4*(left+right)+2*misses
    unpaid = int(abs(lo[list(miss_left)]).sum() + abs(ro[list(miss_right)]).sum())
    assert margins <= 4*(left+right)+2*unpaid
    assert int(lo @ lo) == k*n and int(ro @ ro) <= k*k
    assert 3*margins**2 >= k*k*n
    assert unpaid**2 <= 2*k*misses
    if 3*(8*(left+right))**2 <= k*k*n:
        assert 96*misses >= k*n
    # In an honest task a nonempty return with a negative true
    # margin has a legal word in the other output sector too.
    changed = n*int((lo < 0).sum())+k*int((ro < 0).sum())
    assert 24*changed >= k*n
    return u, v, (left, right, margins, misses)


def matrix(d):
    """All linear forms on (1,j,j^3) for j in the binary field."""
    n = 1 << d
    h = {1: 3, 2: 7, 3: 11, 4: 19, 5: 37, 6: 67}[d]

    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & n:
                a ^= h
        return c

    assert all(mul(a, b) for a in range(1, n) for b in range(1, n))
    cols = [1+2*(j+n*mul(j, mul(j, j))) for j in range(n)]
    assert len({a ^ b for a in cols for b in cols if a < b}) == n*(n-1)//2
    k = 2*n*n
    signs = np.array([(-1)**x.bit_count() for x in range(k)])
    return signs[np.arange(k)[:, None] & cols]


def bypass(A):
    """Honest u is the sign of the row sum. Honest v is all positive.
    Left requests are forced, right requests permit specified inversions."""
    k, n = A.shape
    u = sign(A.sum(axis=1))
    gap = A.T @ u
    assert np.array_equal(A.T @ A, k*np.eye(n, dtype=int))
    assert int(gap @ gap) <= k*k
    allowance = np.zeros((n, k), dtype=bool)
    load = np.zeros(k, dtype=int)
    for j, excess in enumerate(gap):
        if excess <= 0:
            continue
        ids = np.nonzero(u*A[:, j] > 0)[0]
        take = (excess+1)//2
        chosen = ids[np.argsort(load[ids], kind="stable")[:take]]
        allowance[j, chosen] = True
        load[chosen] += 1
        assert np.count_nonzero(u*A[:, j] > 0) - take >= k//2
    pred = np.where(allowance, -u, u)
    us, vs, charge = check(A, np.ones_like(A), pred)
    assert np.array_equal(us, u) and np.all(vs == 1)
    assert np.array_equal(load, allowance.sum(axis=0))
    assert load.max() <= isqrt(n)+2
    assert charge[0] == charge[3] == 0 and charge[1] == load.sum()
    assert 3*charge[2]**2 >= k*k*n
    return charge, int(load.max())


def growing():
    for d in range(1, 7):
        A = matrix(d)
        k, n = A.shape
        least = k*n
        tests = 0
        for i, v in enumerate(product((1, -1), repeat=n)):
            if n > 8 and i == 48:
                break
            z = A @ v
            assert int(sum(z*z)) == k*n
            assert int(sum(z**4)) == k*(3*n*n - 2*n)
            least = min(least, int(abs(z).sum()))
            assert 3*least**2 >= k*k*n
            tests += 1
        charge, maximum = bypass(A)
        print("matrix", k, n, "moments", tests, "least tested", least,
              "paid", charge, "max exceptions", maximum, flush=True)


def tiny():
    """Name 1 is side, 2 and 3 are address, 4 permits exceptions.
    Names 5..8 are four claims (5 is padding on left), 9 flips the marker
    on nonzero left addresses only. Right address zero is empty."""
    rows = [(-1, 2, 3), (-9, 2, 3), (9, 1, -2), (9, 1, -3)]
    for x, y in product((-2, 2), (-3, 3)):
        rows.append((5, x, y))
    for z in (-4, 4):
        rows.append((-9, -1, z))
    for j in range(1, 4):
        q = 5 + 1 + (j % 3)
        rows.extend(((1, q, 4), (1, q, -4), (-1, -q, 4)))
        rows += [(-1, -q, i if j >> (i-2) & 1 else -i) for i in (2, 3)]
    rows = tuple(sorted({tuple(sorted(cl, key=abs)) for cl in rows}))
    assert len(rows) == 25
    return rows


def read_body():
    A = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    clauses = tiny()
    p = HashBody(9, clauses)
    mask = sum(1 << j for j in range(6, 10))
    stats = Counter()
    print("body", len(p.source), p.n, len(p.base), p.prefix, flush=True)
    for z, perm in product(range(2), repeat=2):
        L, R = [], []
        recorded = []
        for head in range(8):
            side, j = head & 1, head >> 1
            val = head | (perm << 3)
            eq = tuple((2 << h) | (val >> h & 1) for h in range(4))
            visible, eqs, probe, shift, verify = fixture(p, eq, mask, z)
            assert (eqs, probe, shift) == (eq, mask, z)
            rows = tuple(visible) + tuple((i+1 if t & 1 else -1-i,)
                                         for i, t in enumerate(eqs))
            options = {w for w in range(512) if satisfies(rows, w)}
            dead = side == 1 and j == 0
            assert len(options) == (0 if dead else 2 if side and perm else 1)
            seen = set()
            for h in range(32):
                w = val+16*h
                response = ((probe & (2*w+1)).bit_count() & 1) ^ shift
                if w in options:
                    seen.add(response)
                # Full checks on both arms, including one false continuation.
                if w in options or h == 0:
                    for trial in (0, 1):
                        ok = verify(w, trial)
                        assert ok == (w in options and trial == response)
                        stats["calls"] += 1
                        stats["OK"] += ok
            # Compare the same weak modes without the direct branch.
            picked, paths, _ = nested(9, rows, 3, 3, ballot, z)
            if dead:
                assert picked is None and not seen
                stats["empty"] += 1
                continue
            if picked is None:
                stats["miss", perm] += 1
                valid = [path for path in paths if genuine(path, options)]
                assert valid
                certify(valid[0], 3, ballot, z)
            else:
                assert picked in options
            # The prepass uses only the received conjunction. Both claims
            # for a live exception were tested before choosing the larger.
            word = max(options)
            x = np.array([1 if word >> (4+i) & 1 else -1 for i in range(4)])
            if side:
                R.append(x)
                score = -int(A[:, j-1] @ x)
            else:
                L.append(x[1:])
                score = int(A[j] @ x[1:])
            out = ((probe & (2*word+1)).bit_count() & 1) ^ shift
            assert out == (int(score >= 0) ^ z)
            assert len(seen) == (2 if perm and side else 1)
            recorded.append((head, out))
        u, v, price = check(A, np.array(L), np.array(R))
        assert price == ((0, 3, 12, 0) if perm else (12, 0, 12, 0))
        print("sign", z, "permitted", perm, "answers", recorded, "cost", price,
              flush=True)
    assert stats["calls"] == 132 and stats["OK"] == 34
    print("signed", dict(stats), flush=True)
    # All patterns of missed rows, reduced to the real supports here.
    total = 0
    for flips in product((1, -1), repeat=3):
        R = np.tile([1, -1, -1, -1], (3, 1))
        for j, u in enumerate(flips):
            R[j, 1+(j+1) % 3] = u
        for missing in range(128):
            left = [i for i in range(4) if missing >> i & 1]
            right = [i for i in range(3) if missing >> (i+4) & 1]
            check(A, np.ones_like(A), R, left, right)
            total += 1
    print("missing-row patterns", total)


if __name__ == "__main__":
    growing()
    read_body()
