"""Index norm columns by orbits of conjugate roots. No missing-polynomial search."""

from collections import Counter
from itertools import product

import numpy as np


def arrays(Q):
    f = {16: 19, 256: 285}[Q]

    def mul(a, b):
        s = 0
        while b:
            if b & 1:
                s ^= a
            b >>= 1
            a <<= 1
            if a >= Q:
                a ^= f
        return s

    def power(a, n):
        x = 1
        for _ in range(n):
            x = mul(x, a)
        return x

    def trace(a):
        out = 0
        for _ in range(Q.bit_length() - 1):
            out ^= a
            a = mul(a, a)
        return out

    c = next(z for z in range(Q) if trace(z))
    assert trace(c) == 1
    # u^2=u+c, conjugate u+1. Evaluate the order-15 character using
    # the (Q-1)/15 power, without discrete logarithms outside μ15.
    t = (Q - 1) // 15
    labels = {power(2, t * i): i for i in range(15)}
    assert len(labels) == 15
    char = [-1] + [labels[power(a, t)] for a in range(1, Q)]
    return c, char, np.array([[mul(a, b) for b in range(Q)] for a in range(Q)])


def orbit(Q, points):
    c, chi, P = arrays(Q)

    def norm(x, b):
        return P[x, x ^ b] ^ P[P[b, b], c]

    roots = [(a, b) for a, b in product(range(Q), range(1, Q)) if a < (a ^ b)]
    cols = [(b, int(norm(a, b))) for a, b in roots]
    M = np.array([[chi[norm(x ^ a, b)] for a, b in roots] for x in points])
    assert M.min() >= 0 and len(set(cols)) == len(roots) == Q * (Q - 1) // 2
    return cols, M


def projects(X, q):
    first = {}
    other = []
    for i, v in enumerate(X.T.tolist()):
        v0 = next((t % q for t in v if t % q), 0)
        w = tuple(t * pow(v0, -1, q) % q for t in v) if v0 else ()
        if not w or w in first:
            other.append(i)
        else:
            first[w] = i
    return other


def check_norm(Q):
    c, chi, P = arrays(Q)
    # Norm by q-th Frobenius on u^2=u+c. Verify every lifted character value.
    v = np.arange(Q * Q)
    a, b = v % Q, v // Q
    x, y = a, b
    for _ in range(Q.bit_length() - 1):
        x, y = P[x, x] ^ P[P[y, y], c], P[y, y]
    assert np.array_equal(x, a ^ b) and np.array_equal(y, b)
    norm = P[a, x] ^ P[P[b, y], c]
    assert not np.any(P[x, b] ^ P[y, a] ^ P[b, y])
    assert norm[0] == 0 and np.min(norm[1:]) >= 1
    exponents = np.array(chi)[norm]
    assert list(np.bincount(exponents[1:])) == [(Q * Q - 1) // 15] * 15
    assert np.array_equal(exponents[1:Q], 2 * np.array(chi[1:]) % 15)
    print("norm", Q, "trace parameter", c, "per exponent", (Q * Q - 1) // 15)


def small():
    Q = 16
    _, _, P = arrays(Q)
    A = sorted({int(i ^ P[i, i]) for i in range(Q)})
    col, X = orbit(Q, A)
    assert A == list(range(8)) and len(col) == 120
    # Over this field the 32nd and second powers coincide. Try
    # all two-prime combinations on an additive plane of four rows.
    a, b = [np.array(list(product(range(q), repeat=4))) @ X[:4] % q for q in [3, 5]]
    assert [len(projects(X, q)) for q in (3, 5)] == [12, 4]
    for k, missing in ((0, 80), (1, 80), (40, 368)):
        n = (a[:, k:] == 0).astype(int) @ (b[:, k:] == 0).T
        assert n.shape == (81, 625) and np.count_nonzero(n == 0) == missing
        print("omitted", k, "no common zero", missing)
    # Check all frequency types including one prime absent. A
    # zero exponent at an evaluation point contributes a unit.
    S = Counter()
    mod = np.array([0] + arrays(Q)[1][1:])
    for w in product(range(15), repeat=4):
        k = sum(i != 0 for i in w)
        j = np.array(w)
        first = np.bincount((j @ X[:4]) % 15, minlength=15)
        # Remove the subfield by computing its norm contribution directly.
        base = [
            (2 * sum(w[x] * mod[i ^ x] for x in range(4))) % 15
            for i in range(Q)
            if i >= 4 or w[i] == 0
        ]
        assert len(base) == Q - k
        full = 2 * first + np.bincount(base, minlength=15)
        assert sum(full) == Q * Q - k
        if k:
            # Numerical comparison only. Integer zero counts above use no
            # character-sum approximation.
            val = full @ np.exp(2j * np.pi * np.arange(15) / 15)
            assert abs(val) <= (k - 1) * Q + 1e-9
            S[k] += 1
    assert S == {1: 56, 2: 1176, 3: 10976, 4: 38416}
    print("nontrivial characters by roots", sorted(S.items()))


def large():
    col, M = orbit(256, range(15))
    full = sorted(range(len(col)), key=col.__getitem__)
    order = full[:32600]
    X = M[:, order]
    a, b = [set(projects(X, q)) for q in (3, 5)]
    assert (len(a), len(b), len(a & b), len(a | b)) == (161, 28, 4, 185)
    p = sorted(a | b) + [i for i in range(len(order)) if i not in a and i not in b]
    X = X[:, p]
    for k, expected in [(0, 2074), (311, 2051), (312, 2051)]:
        Y = X[:, k:]
        e, f = [np.array(list(product(range(q), repeat=3))) @ Y[[0, 6, 14]] % q for q in [3, 5]]
        W = (e == 0).astype(int) @ (f == 0).T
        assert W.shape == (27, 125) and W.min() == expected
        if k:
            assert not any(projects(Y, q) for q in [3, 5])
        print("short", k, "minimum on restricted channels", W.min())

    for q, sites in [(3, [312, 1406, 22054]), (5, [315, 1407, 2225])]:
        V = X[:, sites]
        assert not np.any((V[:, 0] + V[:, 1] - 2 * V[:, 2]) % q)
        assert np.any((V[:, 0] + V[:, 1] - V[:, 2]) % q)
        print("triple", q, [col[order[p[i]]] for i in sites])

    # Compare to the signed producer only after all counts are complete.
    from deterministic_common_zeros_from_irreducible_quadratics import (
        evaluation,
        scaled,
    )

    poly, cols, prod = evaluation(256, range(15))
    assert poly == 285 and cols == [col[i] for i in full]
    assert np.array_equal(M[:, full], prod)
    G, exc = scaled()
    assert np.array_equal(X, G) and exc == sorted(a | b)


def margins(Q, rows, loss):
    total = Q * (Q - 1)
    parent = (total - 14 * rows * Q + 29) // 30
    sharper = (total - 14 * rows * (Q - 1) + 29) // 30
    result = (parent, parent - loss, sharper, sharper - loss)
    print("Q", Q, "before/after losses, parent then sharpened", result)
    return result


def first_size():
    Q = 1 << 20
    poly = Q + 9

    def double(x):
        return x * 2 ^ (poly if x >= Q // 2 else 0)

    v = 1
    for count in range(1, Q):
        v = double(v)
        if v == 1:
            break
    assert count == Q - 1

    # Build just the additive image, by a binary basis of inputs.
    def times(x, y):
        out = 0
        while y:
            if y & 1:
                out ^= x
            x = double(x)
            y >>= 1
        return out

    A = {0}
    for i in range(20):
        v = 1 << i
        for _ in range(5):
            v = times(v, v)
        v ^= 1 << i
        A |= {v ^ x for x in A}
    assert len(A) == 32768 and 0 in A
    B = Q * (Q - 1) // 2
    assert B == 549755289600
    assert margins(256, 15, 40 + 312) == (384, 32, 391, 39)
    assert margins(Q, len(A), B // 100 + 1) == (20615808069, 15118255172, 20615823360, 15118270463)
    for q in [3, 5]:
        assert 2 * ((Q - 1) + (q - 1) * len(A)) < q * (Q - 1)
    print("production", Q, "row count", len(A))


if __name__ == "__main__":
    for Q in (16, 256):
        check_norm(Q)
    small()
    large()
    first_size()
