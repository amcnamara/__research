"""One quantum example per seed, using the original signed mask and tag body.

The read is always a mask Hadamard, full odd-sum decoder and source test.
No state inverse and no inferences from the measured answer are used.
"""
from fractions import Fraction
from itertools import product
from math import sqrt

import numpy as np

from check_search_from_aggregate_forced_bias import (
    Alphabet, HashBody, alphabet, parity, public_rows, vector_sum, verify, walsh,
)


def rows(n, false=False):
    force = [(-i, a, b) for i in range(4, n+1)
             for a, b in product((1, -1), (2, -2))]
    root = [c for i, c in enumerate(alphabet(3)) if false or i not in (1, 2, 4)]
    return root + force


def close(x, y):
    np.testing.assert_allclose(x, y, atol=2.e-12, rtol=2.e-12)


def read(v):
    """Integer transform by columns, answer and inaccessible registers retained."""
    v = np.array(v, dtype=np.int64).reshape(len(v), -1)
    return np.stack([walsh(col) for col in v.T], axis=1)


def stochastic(p, representative, z, forced, verified, cut):
    # The same per-address measurement probabilities in the two records.
    N = 1 << p.D
    m = 1 << p.field.degree
    L = m-cut
    disc = 2*L*L-cut*cut
    x = np.array([parity(h & representative)^z for h in range(N)])
    bad = (np.arange(N) >> (p.D-p.field.degree)) < cut
    assert bad[forced].sum()*m == cut*forced.sum()
    # Exact real amplitudes (A + sqrt(disc) B)/(2L).
    A, B = np.zeros((2, N, 2), dtype=np.int64)
    for h, b in enumerate(x):
        if bad[h]:
            A[h, b^1] = 2*L
        else:
            A[h, b], A[h, b^1] = cut, -cut
            B[h, :] = 1
    assert np.all(((A*A+disc*B*B).sum(1)) == 4*L*L)
    assert np.all((A*B).sum(1) == 0)
    Ahat, Bhat = read(A), read(B)
    support = (np.any(Ahat != 0, axis=1) | np.any(Bhat != 0, axis=1))
    assert not np.any(support & verified)
    assert not any(p.field.unpack(int(i), p.t) for i in np.flatnonzero(support))
    assert not support[representative]
    common = (A+sqrt(disc)*B)/(2*L)
    assert common.min() >= 0
    signed = common[:, 0]**2-common[:, 1]**2
    actual = ((1-2*x[forced])*signed[forced]).mean()
    close(actual, (sqrt(disc)/L - 1)*cut/m)
    # Classical mixture of deterministic tables, independent draws across h.
    # Gram after discarding the answer, then apply both mask transforms.
    gram = (1 + np.outer(signed, signed))/2
    np.fill_diagonal(gram, 1.)
    row = np.array([(-1)**parity(i & representative) for i in range(N)])
    hit = row@gram@row/N**2
    close(hit, (actual**2+(1-(signed**2).mean())/N)/2)
    assert hit >= actual**2/2-1.e-12 > 0
    return actual, hit


def deterministic(tag, z, forced, verified, hull, phases):
    N = len(forced)
    labels = np.arange(N)
    bit = np.array([parity(int(i) & tag)^z for i in labels])
    sign = 1-2*bit
    v = np.eye(2, dtype=int)[bit]
    transform = read(v)
    assert sum((transform[verified]**2).flatten())*2 == N*N
    assert sum((transform[hull]**2).flatten())*2 == N*N
    # Copying every mask out makes the marginal diagonal.
    assert Fraction(int(verified.sum()), N) == Fraction(49, 1024)
    if tag == 767:
        shifted = read(v*((1-2*((labels>>1) & 1))[:, None]))
        assert np.flatnonzero(np.any(shifted, axis=1)).tolist() == [2, 765]
        assert not np.any(shifted[verified])
    # Address leakage and uncontrolled signs on all flexible addresses.
    # Among forced h, corrupt a specified number by a pi phase.
    for bad in phases:
        keep = forced.astype(int)
        keep[np.flatnonzero(forced)[:bad]] = -1
        # One common label on forced h. The other labels are orthogonal
        # singletons and each contributes 1/N² to every output.
        block = read(v*keep[:, None])
        obs = (np.sum(block[hull]**2)+len(hull)*(N-int(forced.sum())))/N**2
        corr = (keep[forced]*sign[forced]**2).mean()
        close(corr, 1-2*bad/forced.sum())
        assert obs >= forced.mean()*corr**2/2 - 1.e-12
    return Fraction(1, 2)

def tiny():
    yes, no = (HashBody(3, rows(3, b)) for b in (False, True))
    labels = [yes.field.tag(x, yes.t) for x in range(8)]
    assert yes.D == no.D == 10
    N = 1 << yes.D
    dec = [yes.field.unpack(a, yes.t) or [] for a in range(N)]
    verified = np.array([any(yes.verified(i) for i in L) for L in dec])
    assert not any(no.verified(i) for L in dec for i in L)
    assert verified.sum() == 49
    physical = 0
    comparisons = 0
    table = {}
    for take, z in product(range(8), range(2)):
        live = [i for i in (1, 2, 4) if take & i]
        hashes = ((take ^ 7) << 1,)+(0,)*(yes.q-2)
        for p in (yes, no):
            h = (137*take + 699*z) % N
            history = p.history(1, 4, hashes, h, z)
            pins = public_rows(p, None, history)
            for i, b in product((1, 2, 4, 7), range(2)):
                word = p.complete(history, b, [i])
                assert verify(p, history, b, pins[b], word) == (
                    p is yes and i in live and b == z ^ parity(h & labels[i]))
                physical += 1
        if not live:
            continue
        hull = [labels[i] for i in live]
        if take == 7:
            hull.append(vector_sum(hull))
            assert hull[-1] == 767 and dec[hull[-1]] == live
        for a in hull:
            assert all(x in live for x in dec[a])
        forced = np.array([len({parity(a & h) for a in hull}) == 1 for h in range(N)])
        assert forced.sum()*len(hull) == N
        deterministic(hull[-1], z, forced, verified, hull, (0, 1, 15, 64))
        for representative in (labels[i] for i in live):
            for m in (1, 2, 3):
                score = stochastic(yes, representative, z, forced, verified, m)
                close(score, table.setdefault(m, score))
                comparisons += 1
    print("physical trials", physical, "comparison pairs", comparisons,
          "tags decodable", sum(bool(L) for L in dec), "verified", int(verified.sum()))
    for k, (x, y) in table.items():
        print("fraction", k, "/ 8, correlation", x, "pure 0 vs mixed selected label", y)
    # Hash probabilities for the old response that lies on singletons.
    dead, single, pair, triple = (Fraction(x, 1 << 25)
                                  for x in (10235191, 2947035, 1198245, 19173961))
    p = single + pair/2 + triple/4
    assert dead+single+pair+triple == 1
    # A constant on dead or on pairs gives only label zero.
    # A reversed parity on a singleton leaves its spectrum unchanged.
    assert (triple/4-single)/p == Fraction(7385821, 33358591)
    print("direct clean", (triple+single)/2, "copied", Fraction(49, 1024))


def growing():
    lo, hi = Fraction(1, 2), Fraction(3, 5)
    for _ in range(125):
        a = (lo+hi)/2
        if a*(a+1)*(a+2) < 2:
            lo = a
        else:
            hi = a
    root = float((lo+hi)/2)
    beta = 2*root*root + 3*root - 2
    count = 0
    for n in (3, 4, 5, 8, 9, 32):
        f = Alphabet(n)
        t = max(3, n.bit_length()**2-1)
        M = 1 << f.degree
        cut = round(M*root/(1+root))
        a = cut/(M-cut)
        delta = cut/M*(sqrt(2-a*a)-1)
        assert delta <= beta + 2.e-15
        print(n, f.degree, t, "cut", cut, "of", M, "correlation", delta)
        if n in (3, 4, 5):
            for x in (1, 2, 4):
                u = f.tag(x, t)
                assert f.unpack(u, t) == [x]
                for h in range(1, M):
                    assert f.unpack(u ^ (h << (1+(t-1)*f.degree)), t) is None
                    count += 1
    print("all high shifts through n=5 rejected", count, "limit", beta)


if __name__ == "__main__":
    tiny()
    growing()
