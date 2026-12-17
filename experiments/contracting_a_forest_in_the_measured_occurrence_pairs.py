"""Recover a measured parity by Euler derivative identities.

An initial forest costs no tests. Further choices use sampled evaluations.
The finite comparison then verifies every proposed identity by grouping
the exterior coefficients. No sampling is needed to accept an answer.
"""

import gc
from collections import Counter
from random import Random

from pricing_an_extra_label_on_a_measured_pfaffian import (
    base,
    chart,
    compact,
    edges,
    force,
    gram,
    insert,
    invneg,
    join,
    kind,
    matrix,
    p,
    pf6,
    signed,
    table,
)


def nulls(piv, n):
    for f in range(n):
        if f in piv:
            continue
        x = [int(j == f) for j in range(n)]
        for j, r in reversed(list(piv.items())):
            x[j] = -sum(a * b for a, b in zip(r, x)) % p
        yield x


def correction_space(piv, d):
    sp = {}
    for v in nulls(piv, d):
        insert(sp, v[:6])
    return sp


def propose(M, rng, powers):
    # D_k=z_k partial_k-1. Probe using the old Wick ratios. Leaving
    # z[k] zero ONLY in table() gives the derivative (inverse held fixed).
    n = len(M)
    d = 6 * (1 + (n - 1) * len(powers))
    keys = [{} for j in M]
    active = set(range(n))
    rank = [0] * n
    for it in range(d + 20):
        z = [rng.randrange(1, p) for _ in M]
        W = invneg(matrix(M, z))
        if W is None:
            continue
        g = gram(M, W)
        for j in sorted(active):
            b = table(g, z, j)
            r = b[:]
            for k in range(n):
                if k == j:
                    continue
                for power in powers:
                    a = z[:]
                    if power == 1:
                        a[k] = 0
                    probe = table(g, a, j, k)
                    r.extend(
                        ((-1) ** (power - 1) * (z[k] * x - y)) % p
                        for x, y in zip(probe, b)
                    )
            insert(keys[j], r)
            if it and it % 8 == 0:
                if len(keys[j]) == rank[j] and it >= 24:
                    active.remove(j)
                rank[j] = len(keys[j])
        if not active:
            break
    for j, K in enumerate(keys):
        for v in correction_space(K, d).values():
            b, a = kind(v)
            for t in range(1, p):
                if (1 + b * t + a * t * t) % p == 0:
                    return j, tuple((u + t * q) % p for u, q in zip(base, v))
    return None


def coefficient_rows(M, j):
    n = len(M)
    pairs = [
        (i, dict(A), dict(B))
        for i, (a, b, c, d) in enumerate(M)
        if i != j
        for A, B in [(a, b), (c, d)]
    ]

    def red(x, K):
        y = x.copy()
        for h, r in K.items():
            a = y.pop(h, 0)
            if a:
                for k, u in r.items():
                    w = (y.get(k, 0) - a * u) % p
                    if w:
                        y[k] = w
                    elif k in y:
                        del y[k]
        return y

    def augment(x, K, t):
        y = red(x, K)
        if not y:
            return 0
        h = min(y)
        v = y.pop(h)
        z = pow(v, -1, p)
        t *= -1 if (h - sum(k < h for k in K)) % 2 else 1
        K[h] = {k: v * z % p for k, v in y.items()}
        return t * v % p

    co = {}
    d = [0] * n
    stats = Counter()

    def rec(start, r, K, t):
        stats["nodes"] += 1
        if r == 0:
            I = [i for i in range(2 * n) if i not in K]
            V = [red(dict(x), K) for x in M[j]]
            a, b = I
            s = [
                t
                * (V[u].get(a, 0) * V[v].get(b, 0) - V[u].get(b, 0) * V[v].get(a, 0))
                % p
                for u, v in edges
            ]
            if any(s):
                stats["terms"] += 1
                key = tuple(d[:j] + d[j + 1 :])
                if key in co:
                    s = [(x + y) % p for x, y in zip(co[key], s)]
                co[key] = s
            return
        for h in range(start, len(pairs) - r + 1):
            i, A, B = pairs[h]
            L = K.copy()
            q = augment(A, L, t)
            if not q:
                continue
            z = augment(B, L, q)
            if not z:
                continue
            d[i] += 1
            rec(h + 1, r - 1, L, z)
            d[i] -= 1

    rec(0, n - 1, {}, 1)
    return co, stats


def exact_space(co, powers):
    # One row per monomial. This is a finite verification step only.
    R = {}
    n = len(next(iter(co)))
    d = 6 * (1 + n * len(powers))
    for x, v in co.items():
        insert(R, v + [((a - 1) ** k * b) % p for a in x for k in powers for b in v])
    return correction_space(R, d)


def forest(H, mask):
    M = chart(H, mask)
    L = list(range(len(M)))
    factor = 1
    # First clause meets every name once. Then one site per remaining
    # clause connects that fresh clause to the first name.
    for i in [0, 1, 2] + [3 * j for j in range(1, 7)]:
        j = L.index(i)
        L.pop(j)
        f, M = compact(M, j, join)
        factor = factor * f % p
    return M, L, factor


def result(H, mask, powers):
    M, L, factor = forest(H, mask)
    rng = Random(61)
    trace = []
    total = Counter()
    while M:
        j, w = propose(M, rng, powers)
        co, stats = coefficient_rows(M, j)
        total.update(stats)
        total["grouped"] += len(co)
        sp = exact_space(co, powers)
        d = len(sp)
        insert(sp, [(u - v) % p for u, v in zip(w, base)])
        assert len(sp) == d and pf6(w) == 0
        trace.append((L.pop(j), w))
        f, M = compact(M, j, w)
        factor = factor * f % p
    print("identity", powers, trace, "factor", factor, total, flush=True)
    assert factor in (1, p - 1)
    return 1 if factor == 1 else -1


def compare(H, mask):
    M, L, _ = forest(H, mask)
    second = (2,)
    stats = Counter()
    for j, i in enumerate(L):
        co, _ = coefficient_rows(M, j)
        B = exact_space(co, second)
        if i == 20:
            assert list(B.values()) == [[1, 0, 0, 1, 1, 0]]
            assert kind(next(iter(B.values()))) == (1, 0)
        else:
            assert not B
        if i == 5:
            assert not exact_space(co, (1,))
            C = exact_space(co, (1, 2))
            assert len(C) == 1 and kind(next(iter(C.values()))) in ((1, 0), (100, 0))
        stats[len(B)] += 1
    _, U = compact(M, L.index(20), (0, 0, 0, 100, 100, 1))
    for j in range(len(U)):
        co, _ = coefficient_rows(U, j)
        assert not exact_space(co, second)
    print("second power only", stats, "then", len(U), "zeros", flush=True)


def predict(H, mask):
    compare(H, mask)
    signs = [result(H, mask, powers) for powers in ((1,), (1, 2))]
    assert signs[0] == signs[1]
    return signs[0]


if __name__ == "__main__":
    for old in (1, 2):
        assert predict(force((1, 2, 3), old), 2) == (1 if old == 1 else -1)
    for old in (1, 2):
        gc.disable()
        try:
            signed(old, extra=predict)
        finally:
            gc.enable()
            gc.collect()
