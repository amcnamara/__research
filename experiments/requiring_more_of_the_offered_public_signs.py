"""Public claims about existence versus the actual maximum positive list.

An offered positive bit is witnessed by any simultaneously supported pair
containing it. The same pair can be shared between all cells. Threshold
pins inside the support rule and ordinary pins on the returned list have
different effects even when they request the same count.
"""
from collections import Counter
from itertools import product

import numpy as np

from checking_prior_witness_corrections_on_the_signed_rows import HashBody, fixture
from restarting_the_signed_search_from_a_deleted_prefix import ballot, certify, genuine, nested, satisfies
from testing_claims_in_both_directions_of_a_public_list import matrix


def winner(A, live, counts):
    # At least counts[i] entries must be positive. Take all useful
    # positive entries, then only the adverse ones needed to qualify.
    useful = (A > 0) @ live.astype(int)
    maximum = 2*(useful-np.maximum(counts-useful, 0))-A.sum(axis=1)
    return (live.sum() >= counts) & (maximum >= 0)


def settle(A, r, q):
    k, n = A.shape
    x, y = np.ones(k, dtype=bool), np.ones(n, dtype=bool)
    for turn in range(1+k+n):
        xx, yy = winner(A, y, r), winner(-A.T, x, q)
        assert np.all(xx <= x) and np.all(yy <= y)
        if np.array_equal(xx, x) and np.array_equal(yy, y):
            return x, y, turn
        x, y = xx, yy
    raise AssertionError("strict descent too long")


def report(A, source, targets, counts):
    # Here every task is nonempty. Compute minimum number of omissions
    # needed to realize the advertised sign using legal sublists.
    assert np.all(source.sum() >= counts)
    actual = A @ (2*source.astype(int)-1)
    assert np.all((actual >= 0) <= targets)
    holes = np.maximum(0, -actual+1)//2
    holes[~targets] = 0
    assert np.all(holes <= (A < 0) @ source.astype(int))
    assert np.all(holes+counts <= source.sum())
    return holes, int((targets & (actual < 0)).sum())


def price(A, r, q):
    k, n = A.shape
    x, y, _ = settle(A, r, q)
    if y.sum() < np.max(r) or x.sum() < np.max(q):
        return None
    a, l = report(A, y, x, r)
    b, h = report(-A.T, x, y, q)
    holes = int(a.sum()+b.sum())
    assert 3*(4*holes)**2 >= k*k*n
    assert 24*(l*n+h*k) >= k*n
    # Count addresses needing strictly more than 1/(16 sqrt(3n))
    # of the width in omissions. Both budgets are address-specific.
    p = int((3*n*(16*a)**2 > n*n).sum())
    t = int((3*n*(16*b)**2 > k*k).sum())
    assert 96*(p*n+t*k) >= k*n
    return holes, l, h


def selected(source, weights, count):
    # Independent direct search on subsets.
    scores = [sum(a*(2*int(i in chosen)-1) for i, a in enumerate(weights))
              for mask in range(1 << len(weights))
              if len(chosen := {i for i in range(len(weights)) if mask >> i & 1})
              >= count and chosen <= source]
    return bool(scores and max(scores) >= 0)


def local(A):
    k, n = A.shape
    for weights in (A, -A.T):
        height, width = weights.shape
        for bits in product((False, True), repeat=width):
            flag = np.array(bits)
            source = set(np.flatnonzero(flag))
            for count in range(1+width):
                assert winner(weights, flag, count).tolist() == [
                    selected(source, row, count) for row in weights.tolist()]
    return k*(1 << n)*(1+n) + n*(1 << k)*(1+k)


def tiny():
    A = np.array([[-1, -1], [-1, 1], [1, -1], [1, 1]])
    B = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    stats = Counter()
    for matrix0 in (A, B):
        stats["direct"] += local(matrix0)
        k, n = matrix0.shape
        for a, b in product(range(n+1), range(k+1)):
            r, q = np.full(k, a), np.full(n, b)
            supports = []
            for bits in product((False, True), repeat=k+n):
                x, y = set(np.flatnonzero(bits[:k])), set(np.flatnonzero(bits[k:]))
                if (all(selected(y, matrix0[i].tolist(), a) for i in x) and
                        all(selected(x, (-matrix0[:, j]).tolist(), b) for j in y)):
                    supports.append(bits)
            xx, yy, _ = settle(matrix0, r, q)
            assert tuple(xx)+tuple(yy) == tuple(map(any, zip(*supports)))
            assert tuple(xx)+tuple(yy) in supports
            stats["supported"] += len(supports)
            stats["trials"] += 1 << (k+n)
            stats["viable"] += price(matrix0, r, q) is not None
    # All (3^4)*(5^2) personalized thresholds on the first matrix.
    for counts in product(range(3), range(3), range(3), range(3), range(5), range(5)):
        result = price(A, np.array(counts[:4]), np.array(counts[4:]))
        stats["personal", result is not None] += 1
    print("direct controls", dict(stats), flush=True)


def cliff():
    for d in range(1, 7):
        A = matrix(d)
        k, n = A.shape
        live = A.sum(axis=1) >= 0
        w = live.sum()
        counts = (A.T < 0) @ live.astype(int)
        last = int(2*counts.min())
        assert np.all(2*counts == last)
        skip = int(w-last)
        assert int(abs(A.sum(axis=1)).sum()) == 2*n*skip
        assert 4*n*skip**2 <= k*k <= 12*n*skip**2
        assert 0 < last < w
        x, y, turns = settle(A, n, last)
        assert np.array_equal(x, live) and y.all()
        assert price(A, n, last) == (skip*n, 0, n)
        xx, yy, drops = settle(A, n, last+1)
        assert not xx.any() and not yy.any()
        # Enforcing exactly the visible preceding size also fails.
        xx, yy, _ = settle(A, n, w)
        assert not xx.any() and not yy.any()
        # Group of negative-coefficient positions per column works,
        # even when the remaining positive ones are collectively adverse.
        for column in A.T:
            useful = np.flatnonzero(live & (column < 0))
            adverse = np.flatnonzero(live & (column > 0))[:len(useful)]
            assert len(useful)+len(adverse) == last
            assert sum(column[np.r_[useful, adverse]]) == 0
        print("rows", k, "columns", n, "offered", w, "last", last, "skip", skip,
              "sweeps", turns, drops, flush=True)


def chart():
    # Rows --,-+,+-,++; -- is forbidden for each positive assertion.
    # 1..3 offered -+,+-,++; 4,5 right positions; 6..8 chosen from 1..3.
    # 9,10 mean both positive-coefficient entries were taken on the
    # designated right address. Name 11 raises the inside threshold.
    cs = set()

    def add(*row):
        if len(row) == 2:
            fresh = next(i for i in range(1, 4) if all(abs(t) != i for t in row))
            add(*row, fresh)
            add(*row, -fresh)
        else:
            cs.add(tuple(sorted(row, key=abs)))

    for x in range(1, 4):
        for y in (4, 5):
            add(-x, y)
        add(-x-5, x)
        add(-11, x+5)
        for i in range(1, x):
            add(i+5, x+5)
    for j in (1, 2):
        y = j+3
        add(-y, -11)
        add(-y, j)
        add(-y, 3-j, 3)
        a, b, c = 8-j, 8, 8+j
        add(-c, a)
        add(-c, b)
        add(-a, -b, c)
    return tuple(sorted(cs))


def signed():
    cs = chart()
    p = HashBody(11, cs)
    print("body", len(cs), p.n, len(p.base), p.prefix, flush=True)
    # First four marker taps read ++ on the required right table,
    # with the actual left signs --,-+,+-,++. The last two taps test
    # the two right scores. All taps use this one 11-name source.
    masks = (48, 16, 32, 2, 16 ^ (1 << 9), 16 ^ (1 << 10))
    hist = Counter()
    for inner, outer in ((0, 0), (0, 1), (1, 0)):
        true_labels = []
        for j, m in enumerate(masks):
            for sign in range(2):
                eq = (1 << 11 | inner,) + (tuple(1 << i | 1 for i in (6, 7, 8))
                                            if outer else ())
                seen, eqs, mask, z, verify = fixture(p, eq, m, sign)
                assert (eq, m, sign) == (eqs, mask, z)
                rows = tuple(seen) + ((11 if inner else -11,),) + tuple(
                    (i,) for i in (6, 7, 8) if outer)
                options = {w for w in range(2048) if satisfies(rows, w)}
                assert len(options) == (0 if inner else 1 if outer else 5)
                answers = set()
                for w in options | {inner << 10}:
                    d = (w >> 5) & 7
                    truth = (j != 0 if j < 4 else
                             (d & (6 if j == 4 else 5)).bit_count() <= 1)
                    for trial in (0, 1):
                        active = verify(w, trial)
                        assert active == (w in options and trial == int(truth) ^ z)
                        hist["full trials"] += 1
                        hist["accepted"] += active
                    if w in options:
                        answers.add(int(truth))
                assert answers == (set() if inner else {int(0 < j < 4)}
                                   if outer or j < 4 else {0, 1})
                if options:
                    # The greatest set has one legal proof and the
                    # greatest outer list, both taking all offered names.
                    w = max(options)
                    assert w & 255 == 255 and verify(w, (0 < j < 4) ^ z)
                    hist["direct rechecks"] += 1
                if sign == 0:
                    true_labels.append(sorted(answers))
        picked, trace, _ = nested(11, rows, 3, 3, ballot, sign)
        if options and picked is None:
            genuine_paths = [path for path in trace if genuine(path, options)]
            assert genuine_paths
            certify(genuine_paths[0], 3, ballot, sign)
        else:
            assert (not options and picked is None) or picked in options
        print("inside", 2+inner, "outside", 2+outer, true_labels,
              "weak selected", picked, flush=True)
    print("signed", dict(hist), flush=True)


if __name__ == "__main__":
    tiny()
    cliff()
    signed()
