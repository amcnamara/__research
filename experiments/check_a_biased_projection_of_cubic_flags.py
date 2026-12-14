"""Independent single-bit entropy checks in GF(16), with exact probability laws."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from math import exp, log2, prod
from operator import xor

r = (1, 2, 3, 4, 6, 7, 8)
p = tuple(k * (16 - k) for k in r)
rev = 0b1001011
V = range(128)
P = Counter(rev ^ sum((u < k) << i for i, k in enumerate(p)) for u in V)
a = (3, 12, 10, 9, 4, 13, 1)
z = (14, 7, 13, 13, 5, 0, 10)


def x(c, u):
    return reduce(xor, [k for i, k in enumerate(c) if u >> i & 1], 0)


def mul(x, y):
    r = 0
    for i in range(4):
        if y >> i & 1:
            r ^= x
        x = x << 1
        if x & 16:
            x ^= 19
    return r


def cube(x):
    return mul(mul(x, x), x)


def atom(c, d, u):
    return c ^ x(a, u), d ^ x(z, u)


def err(c, d, u):
    t, v = atom(c, d, u)
    return (v ^ cube(t)).bit_count()


e, c, d = min((sum(P[u] * err(c, d, u) for u in P), c, d) for c in range(16) for d in range(16))


def mass(u, r, d):
    return prod(k if u >> i & 1 else d - k for i, k in enumerate(r))


R = [mass(u, r, 16) for u in V]
Q = [mass(u, p, 128) for u in V]
assert all(sum(R[u] * R[u ^ v] for u in V) == Q[v] * 128 for v in V)
assert all(sum(P[u] for u in V if (u ^ rev) >> i & 1) == p[i] for i in range(7))
X = Counter()
for u in P:
    X[x(a, u) ^ c] += P[u]
K = sum(P[u] * log2(P[u] * 128**6 / Q[u ^ rev]) / 128 for u in P)


def dot(t, y):
    return (t & y).bit_count() % 2


def entropy(weights):
    return -sum(w * log2(w / sum(weights)) for w in weights if w) / sum(weights)


def test_joint():
    assert (e, c, d) == (91, 13, 1)
    h = entropy(tuple(X.values()))
    rare = rev ^ 127
    keep = min(F(Q[u ^ rev], 128**6 * P[u]) for u in P)
    assert keep == F(Q[127], 128**6 * P[rare])
    assert K < -log2(keep)
    assert all(F(Q[u ^ rev], sum(Q)) >= keep * F(P[u], 128) for u in V)
    print("rare", F(P[rare], 128), F(Q[127], sum(Q)), keep, "error", F(e, 128), "H,K", h, K)
    ce = c ^ x(a, rev)
    de = d ^ x(z, rev)
    errs = [(x(z, u) ^ de) ^ cube(x(a, u) ^ ce) for u in V]
    assert all(err(c, d, u ^ rev) == errs[u].bit_count() for u in V)
    good = sum(Q[u] for u in V if errs[u].bit_count() <= 1) / sum(Q)
    pg = sum(P[u ^ rev] for u in V if errs[u].bit_count() <= 1) / 128
    assert pg >= 1 - F(e, 128) / 2 and pg * (-log2(good)) <= K + 1
    for t in range(1, 16):
        signs = [1 - 2 * dot(t, y) for y in errs]
        rows = [sum(R[u] * signs[u ^ v] for u in V) for v in V]
        left = sum(Q[u] * signs[u] for u in V)
        assert sum(R[i] * rows[i] for i in V) == left * 128
        square = sum(R[i] * rows[i] ** 2 for i in V)
        assert (left * 128) ** 2 <= sum(R) * square
        term = []
        for v in V:
            y = x(a, v)
            char = [dot(t, cube(y ^ h) ^ cube(y) ^ cube(h)) for h in a]
            value = prod(16 - 2 * r[i] * w for i, w in enumerate(char))
            assert abs(sum(R[u] * signs[u] * signs[u ^ v] for u in V)) == value
            weight = sum(w * q for w, q in zip(char, p)) / 128
            assert value / sum(R) <= exp(-weight) + 1.0e-14
            term.append(value)
        assert square <= 128 * sum(w * y for w, y in zip(Q, term))
        yield t, F(left, sum(Q)) ** 2


def extend(L, v):
    return L | {x ^ v for x in L}


def dim(L):
    d = len(L).bit_length() - 1
    assert len(L) == 1 << d
    return d


def spaces():
    S = {frozenset([0])}
    for v in range(1, 16):
        S.update({extend(L, v) for L in S})
    assert len(S) == 67
    return sorted(S, key=lambda L: (len(L), sorted(L)))


def distribution(A, weights):
    f = {0: F(1)}
    for h, p0 in zip(A, weights, strict=True):
        nextf = Counter()
        for y, m in f.items():
            nextf[y] += m * (1 - p0)
            nextf[y ^ h] += m * p0
        f = {t: j for t, j in nextf.items() if j}
    return f


def char_test(A, weights, t, squared, stats):
    """Test every maximizing subspace. Each column is priced at its multiplicity."""
    f = distribution(A, weights)

    def polar(u, v):
        return dot(t, mul(mul(u, v), u ^ v))

    radical = {u for u in range(16) if not any(polar(u, v) for v in range(16))}
    stats["radical", dim(radical)] += 1
    assert len(radical) <= 4

    def w(u):
        return sum(x for v, x in zip(A, weights) if polar(u, v))

    W = {y: w(y) for y in f}
    assert float(squared) <= sum(f[y] * exp(-W[y]) for y in f) + 1.0e-14
    if not squared:
        return
    s = 1 - log2(squared)
    g = {y: mass for y, mass in f.items() if W[y] <= s}
    q = sum(g.values())
    assert q >= squared / 2
    stats["proper event"] += int(q < 1)
    u = [sum((h for y, h in g.items() if polar(y, v)), F()) / q for v in A]
    ell = len(A).bit_length()
    delta = F(1, 4 * ell)

    def outside(L):
        return sum(h for v, h in zip(A, weights) if v not in L)

    costs = [(outside(L) + delta * dim(L), L) for L in spaces()]
    best = min(z for z, L in costs)
    for score, L in costs:
        if score != best:
            continue
        stats["maxima"] += 1
        stats["proper choice"] += int(len(L) < 16)
        B = {0}
        piv = []
        for j in sorted(range(len(A)), key=u.__getitem__):
            v = A[j]
            if v in L and v not in B:
                piv.append(j)
                B = extend(B, v)
        assert B == L
        r = dim(L)
        for h in set(u):
            active = sum(weights[j] for j, v in enumerate(A) if v in L and u[j] >= h)
            assert delta * sum(u[j] >= h for j in piv) <= active
        cost = sum(u[j] for j in piv)
        assert delta * cost <= sum(x * v for x, v in zip(u, weights)) <= s
        pi = [sum(polar(y, A[j]) << i for i, j in enumerate(piv)) for y in range(16)]
        assert dim(set(pi)) == r - dim(L & radical) >= r - 2
        dist = {z: sum(h for y, h in f.items() if pi[y] == z) for z in set(pi)}
        entropy_cost = sum(entropy([u[i], 1 - u[i]]) for i in piv)
        assert max(dist.values()) >= 2 ** (-s - entropy_cost) - 1.0e-14
        U = range(1 << r)
        D = [sum((h for v, h in zip(A, weights) if dot(w, pi[v])), F()) for w in U]
        for bias, eta, price, loss in ((F(1, 2), F(1, 4), 6, 4), (F(3, 8), F(1, 8), 8, 8)):
            dual = [bias ** w.bit_count() * (1 - bias) ** (r - w.bit_count()) for w in U]
            z0 = sum((1 - 2 * bias) ** y.bit_count() * h for y, h in dist.items())
            assert z0 == sum(
                dual[w] * prod(1 - 2 * h for v, h in zip(A, weights) if dot(w, pi[v])) for w in U
            )
            if bias == F(3, 8):
                assert z0 >= float(q) * 4 ** (-float(cost)) - 1.0e-14
            else:
                assert z0 == max(dist.values())
            # Use the measured mass so the test is stricter than the analytic lower bound.
            a0 = 1 - log2(z0)
            R = [w for w in U if D[w] <= a0]
            qr = sum(dual[w] for w in R)
            assert qr >= z0 / 2
            retained = {pi[v] for v in A if sum(dual[w] for w in R if dot(w, pi[v])) <= qr * eta}
            T = {0}
            for v in retained:
                T = extend(T, v)
            assert dim(T) <= price * a0
            pull = {j for j in range(16) if pi[j] in T}
            assert dim(pull) <= 4 - r + 2 + dim(T) and outside(pull) <= loss * a0
            assert outside(L) <= outside(pull) + delta * (dim(pull) - r)
            stats["projection"] += 1


def cap(k):
    b = 2**k
    ell = 2 * k + 1
    j = k + 1
    s = 3 + 2 * k + 8 * j
    assert 128 * j <= b
    a = 1 + s * (1 + 8 * ell)
    new = F(1, 2) + F(1 + ell * (1 + k) + (16 * ell + 4) * a, b)
    old = min(
        F(b + 2 + ell * (14 + 2 * k + 12 * s + 2 * s * 2**l + 12 * b * (l + 2) * F(1, 2**l)), 2 * b)
        for l in range(1, k)
    )
    assert new < old
    print("b = 2^", k, "old and new rate", float(old), float(new))
    return new


def rare_zero():
    # 24 independent two-dimensional blocks in a binary basis (addition only).
    # Compare the event X=0 with the much rarer all-active flag pattern.
    A = [1, 2, 3]
    prior = distribution(A, [F(1, 4)] * 3)
    assert prior == {0: F(7, 16), 1: F(3, 16), 2: F(3, 16), 3: F(3, 16)}
    zero = prior[0] ** 24
    assert zero < F(1, 10**8)
    t = -log2(zero)
    # All active implies X=0 but the index description has 72 exceptions.
    k = -log2(F(1, 4) ** 72)
    assert 72 > 2 * 72 / 4 and 72 <= k + 2 * 72 / 4
    print("rare zero log cost, all-active divergence", t, k)


def main():
    rare_zero()
    stats = Counter()
    for t, bs in test_joint():
        char_test(a, tuple(F(x, 128) for x in p), t, bs, stats)
        # A uniform source, 12 occurrences per coordinate, one deterministic,
        # and 16 nonzero flags on the zero column. The original test is the cube.
        A = [1, 2, 4, 8] * 12 + [0] * 16 + [9]
        value = F(sum(1 - 2 * dot(t, cube(u)) for u in range(16)), 16) ** 2
        char_test(A, [F(1, 2)] * 64 + [F(0)], t, value, stats)
        # Very sparse fourth direction and a maximizer tie.
        A = [1, 3, 4, 5, 9, 2, 1]
        weights = [F(x, 48) for x in [23, 11, 17, 8, 4, 0, 2]]
        f = distribution(A, weights)
        value = sum(h * (1 - 2 * dot(t, cube(u))) for u, h in f.items()) ** 2
        char_test(A, weights, t, value, stats)
    print(dict(stats))
    assert stats == Counter(
        {
            "proper choice": 15,
            "proper event": 15,
            "projection": 118,
            "maxima": 59,
            ("radical", 0): 30,
            ("radical", 2): 15,
        }
    )
    assert 7**7 > 2 * 5**8
    for k in (32, 40, 64):
        cap(k)


if __name__ == "__main__":
    main()
