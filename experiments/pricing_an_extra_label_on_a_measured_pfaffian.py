"""Preserve a Pfaffian coefficient on a measured signed challenge.

All arithmetic in this file is in F_101. Random combinations are only
used to propose a pivot or to witness a lower bound on a rank. Each
accepted pivot is checked independently of the samples. Positions in
the signed integration are read with the existing public dictionary.
"""

import gc
from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from choosing_the_last_occurrence_rows_after_a_partial_sign_split import signed
from testing_a_signed_determinant_at_the_true_address import force, rows, tours

p = 101
edges = list(combinations(range(4), 2))
base = (1, 0, 0, 0, 0, 1)
join = (1, 1, 0, 0, 1, 1)
cycle = [18, 7, 8, 0, 19, 11, 12, 4, 5, 6, 16, 14, 3, 10, 17, 9, 1, 20, 15, 13, 2]


def chart(H, mask):
    # The seven clauses share three names. The order at a name is
    # fixed independently of the challenge and the measured answer.
    n = 3 * len(H)
    assert n == 21 and all([abs(x) for x in row] == [1, 2, 3] for row in H)
    assert sorted(cycle) == list(range(n))
    pairs = rows(H)
    out = [None] * n
    for positions in tours(H).values():
        i = positions[0]
        seen = []
        while i not in seen:
            seen.append(i)
            i = cycle[i]
        assert sorted(seen) == positions and i == positions[0]
        for before, i in zip(positions[-1:] + positions[:-1], positions):
            # Undo the default alternative-row permutation in rows().
            a = [(k, v) for k, v in enumerate(pairs[i][0]) if v]
            c = [(k, v) for k, v in enumerate(pairs[before][1]) if v]
            val = -1 if i < 3 and (mask >> i) & 1 else 1
            out[i] = (a, [(n + i, 1)], c, [(n + cycle[i], val)])
    return out


def inc(M, a, b, z):
    for i, u in a:
        for j, v in b:
            M[i][j] += z * u * v
            M[j][i] -= z * u * v


def matrix(M, z, forced=None):
    n = len(M)
    X = [[0] * (2 * n) for i in range(2 * n)]
    for i, (a, b, c, d) in enumerate(M):
        if forced and i == forced[0]:
            x, y = edges[forced[1]]
            inc(X, M[i][x], M[i][y], z[i])
            continue
        inc(X, a, b, z[i])
        inc(X, c, d, z[i])
    return X


def pfaffian(M):
    # symplectic Gram Schmidt congruence
    k = 0
    t = 1
    U = list(range(len(M)))
    while k < len(M):
        a = U[k]
        r = next((j for j in range(k + 1, len(M)) if M[a][U[j]] % p), None)
        if r is None:
            return 0
        if r != k + 1:
            U[r], U[k + 1] = U[k + 1], U[r]
            t = -t
        b = U[k + 1]
        z = M[a][b]
        t = t * z % p
        x = pow(z, -1, p)
        active = [i for i in U[k + 2 :] if M[a][i] % p or M[b][i] % p]
        for idx, i in enumerate(active):
            for j in active[idx + 1 :]:
                v = (M[i][j] - (M[a][i] * M[b][j] - M[a][j] * M[b][i]) * x) % p
                M[i][j] = v
                M[j][i] = -v
        k += 2
    return t


def null(piv):
    for f in range(6):
        if f in piv:
            continue
        x = [int(j == f) for j in range(6)]
        for j, r in reversed(list(piv.items())):
            x[j] = -sum(a * b for a, b in zip(r, x)) % p
        yield x


def pf6(x):
    return (x[0] * x[5] - x[1] * x[4] + x[2] * x[3]) % p


def kind(v):
    return (v[0] + v[5]) % p, pf6(v)


def compact(M, i, omega):
    n = len(M)
    assert not pf6(omega)
    L = [[0] * 4 for j in range(4)]
    for a, (j, k) in zip(omega, edges):
        L[j][k] = a
        L[k][j] = -a % p
    r, s = next(pair for pair in edges if L[pair[0]][pair[1]])
    Z = []
    for row in (L[r], [t * pow(L[r][s], -1, p) % p for t in L[s]]):
        w = [0] * (2 * n)
        for a, v in zip(row, M[i]):
            for j, b in v:
                w[j] = (w[j] + a * b) % p
        Z.append(w)
    piv = {}
    factor = 1
    for y in Z:
        for j, t in piv.items():
            y = [(a - y[j] * b) % p for a, b in zip(y, t)]
        if not any(y):
            return None
        u = next(j for j, t in enumerate(y) if t)
        factor = factor * y[u] * (-1) ** (u - sum(k < u for k in piv)) % p
        piv[u] = [a * pow(y[u], -1, p) % p for a in y]

    def project(x):
        y = [0] * (2 * n)
        for j, a in x:
            y[j] = a
        for j, t in piv.items():
            if y[j]:
                y = [(a - y[j] * b) % p for a, b in zip(y, t)]
        return [
            (j, t)
            for j, t in enumerate(v for k, v in enumerate(y) if k not in piv)
            if t % p
        ]

    return factor, [tuple(project(x) for x in R) for j, R in enumerate(M) if j != i]


def invneg(X):
    n = len(X)
    M = [
        [(v % p) for v in row] + [int(i == j) for j in range(n)]
        for i, row in enumerate(X)
    ]
    for i in range(n):
        j = next((j for j in range(i, n) if M[j][i]), None)
        if j is None:
            return None
        M[i], M[j] = M[j], M[i]
        u = pow(M[i][i], -1, p)
        M[i] = [v * u % p for v in M[i]]
        for j, z in enumerate(M):
            if j != i and z[i]:
                r = z[i]
                M[j] = [(a - r * b) % p for a, b in zip(z, M[i])]
    return [[-x % p for x in z[n:]] for z in M]


def gram(M, Z):
    X = [a for row in M for a in row]
    R = [[sum(v * Z[i][j] for i, v in a) % p for j in range(len(Z))] for a in X]
    return [[sum(v * r[i] for i, v in b) % p for b in X] for r in R]


def table(g, z, j, k=None):
    a, b, c, d = [4 * j + i for i in range(4)]
    vol = a, b, c, d

    @cache
    def pf(I):
        if not I:
            return 1
        if len(I) == 2:
            return g[I[0]][I[1]]
        r = g[I[0]]
        if len(I) == 4:
            _, ii, jj, kk = I
            return (r[ii] * g[jj][kk] - r[jj] * g[ii][kk] + r[kk] * g[ii][jj]) % p
        return (
            sum(
                (1 if i % 2 else -1) * r[I[i]] * pf(I[1:i] + I[i + 1 :])
                for i in range(1, len(I))
            )
            % p
        )

    if k is not None:
        e, f, l, h = [4 * k + i for i in range(4)]

        def q(I):
            return (
                pf(I + (e, f)) + pf(I + (l, h)) - 2 * z[k] * pf(I + (e, f, l, h))
            ) % p
    else:
        q = pf
    shift = z[j] * q(vol)
    result = [
        (q((vol[u], vol[v])) - (shift if r in (0, 5) else 0)) % p
        for r, (u, v) in enumerate(edges)
    ]
    pf.cache_clear()
    return result


def insert(piv, r):
    for j, x in piv.items():
        r = [(a - r[j] * b) % p for a, b in zip(r, x)]
    if any(r):
        j = next(j for j, v in enumerate(r) if v)
        piv[j] = [a * pow(r[j], -1, p) % p for a in r]


def trial(M, rng):
    N = len(M)
    P = {(j, k): {} for j in range(N) for k in [None] + [k for k in range(N) if j != k]}
    left = set(P)
    for number in range(17):
        z = [rng.randrange(1, p) for j in range(N)]
        X = matrix(M, z)
        W = invneg(X)
        if W is None:
            continue
        G = gram(M, W)
        if number == 0:
            # Direct check on three probes with and without a guard.
            top = pfaffian([r[:] for r in X])
            for j in range(min(3, N)):
                for k in (None, (j + 1) % N) if N > 1 else (None,):
                    direct = probe(M, z, j, k)
                    assert direct == [v * top % p for v in table(G, z, j, k)]
        for j, k in sorted(left, key=str):
            r = table(G, z, j, k)
            R = P[j, k]
            insert(R, r)
            if len(R) >= 6:
                left.remove((j, k))
    return P


def probe(M, z, j, k):
    rows = []
    for sign in (1, -1) if k is not None else (1,):
        u = z[:]
        if k is not None:
            u[k] = sign
        u[j] = 0
        value = pfaffian(matrix(M, u))
        u[j] = 1
        rows.append([(pfaffian(matrix(M, u, (j, h))) - value) % p for h in range(6)])
    if k is None:
        return rows[0]
    return [(a - b) * pow(2, -1, p) % p for a, b in zip(*rows)]


def certify(M):
    if M is None:
        return (0, "dependent")
    dim = 2 * len(M)
    active = []
    fixed = []
    for A, B, C, D in M:
        active += [(A, B), (C, D)]

    def rank(U):
        E = {}
        for v in U:
            x = dict(v)
            while x:
                j = min(x)
                a = x[j]
                if j not in E:
                    E[j] = {k: v * pow(a, -1, p) % p for k, v in x.items()}
                    break
                for k, w in E[j].items():
                    r = (x.get(k, 0) - a * w) % p
                    if r:
                        x[k] = r
                    elif k in x:
                        del x[k]
        return len(E)

    budget = [64]

    def rec(fixed, active):
        if len(fixed) == dim:
            return (0, "sat")
        active = [pair for pair in active if rank(fixed + list(pair)) == len(fixed) + 2]
        flat = [v for pair in active for v in pair]
        if rank(fixed + flat) < dim:
            return (0, "def")
        for i, pair in enumerate(active):
            if rank(fixed + flat[: 2 * i] + flat[2 * i + 2 :]) < dim:
                return rec(fixed + list(pair), active)
        budget[0] -= 1
        assert budget[0] >= 0
        a = rec(fixed + list(active[0]), active[1:])
        b = rec(fixed, active[1:])
        if a[1] != "def" or b[1] != "def":
            return (0, "sat")
        return (a[0] + b[0] + 1, "def")

    return rec(fixed, active)


def mass(M):
    H = Counter()
    hits = []
    assert len(M) <= 5
    n = len(M)
    for S in combinations(range(2 * n), n):
        d = [0] * n
        pairs = []
        for i in S:
            j, b = divmod(i, 2)
            d[j] += 1
            for q in M[j][2 * b : 2 * b + 2]:
                a = [0] * (2 * n)
                for k, v in q:
                    a[k] = v
                pairs.append(a)
        z = 1
        for i in range(2 * n):
            k = next((j for j in range(i, 2 * n) if pairs[j][i] % p), None)
            if k == None:
                z = 0
                break
            if k != i:
                pairs[i], pairs[k] = pairs[k], pairs[i]
                z = -z
            z = z * pairs[i][i] % p
            v = pow(pairs[i][i], -1, p)
            for j in range(i + 1, 2 * n):
                m = pairs[j][i] * v % p
                if m:
                    pairs[j] = [(x - m * y) % p for x, y in zip(pairs[j], pairs[i])]
        if z:
            H[tuple(d)] += z
            hits.append((S, z))
    assert all(not x % p for x in H.values())
    return hits


def exact(M, j, guards, candidate, stats):
    # The two non-cross terms vanish separately for the first join,
    # or when both other labels of a fresh clause are required.
    diff = [(v - x) % p for v, x in zip(candidate, base)]
    splits = [diff] if not pf6(diff) else [[0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]
    assert all((sum(x[i] for x in splits) - diff[i]) % p == 0 for i in range(6))
    for v in splits:
        for bits in product((0, 5), repeat=len(guards)):
            N = M
            order = list(range(len(M)))
            for f, Q in zip(
                [j] + list(guards),
                [v] + [[int(t == b) for t in range(6)] for b in bits],
            ):
                z = compact(N, order.index(f), Q)
                order.remove(f)
                if z is None:
                    N = None
                    break
                N = z[1]
            # Include both possible pairs per remaining label as separate
            # options. They may both be used, or both ignored.
            count, mode = certify(N)
            stats["splits"] += count
            stats[mode] += 1
            if mode == "sat":
                stats["cancellations"].append(mass(N))


def next_pair(M, rng):
    for (j, k), C in trial(M, rng).items():
        for v in null(C):
            b, a = kind(v)
            for t in range(1, p):
                if (1 + b * t + a * t * t) % p:
                    continue
                w = tuple((x * t + y) % p for x, y in zip(v, base))
                return j, (() if k is None else (k,)), w
    return None


def measure(H, mask, *, detail=False):
    rng = Random(45)
    for seed in ((6,), (3, 12)):
        M = chart(H, mask)
        order = list(range(21))
        trace = []
        answer = 1
        stats = Counter()
        stats["cancellations"] = []
        while M:
            if len(trace) < len(seed):
                i = seed[len(trace)]
                j = order.index(i)
                G = () if not trace else (order.index(13), order.index(14))
                candidate = join
            else:
                step = next_pair(M, rng)
                if not step:
                    break
                j, G, candidate = step
            exact(M, j, G, candidate, stats)
            trace.append((order[j], tuple(order[r] for r in G), candidate))
            factor, M = compact(M, j, candidate)
            answer = answer * factor % p
            order.pop(j)
        if M:
            continue
        assert answer in (1, p - 1)
        width = max(len(g) for _, g, _ in trace)
        print(
            "pivots",
            len(trace),
            "extra labels",
            width,
            "response",
            answer,
            "checks",
            dict(stats),
            flush=True,
        )
        if detail:
            print(trace, flush=True)
        return answer if answer == 1 else -1, width
    return None


def lower(H, mask):
    M = chart(H, mask)
    rng = Random(61)
    C = trial(M, rng)
    assert len(C) == 21 * 21 and all(len(R) == 4 for R in C.values())
    hist = Counter()
    for i in range(len(M)):
        _, N = compact(M, i, join)
        Q = trial(N, rng)
        assert len(Q) == 20 * 20
        for (j, k), R in Q.items():
            assert len(R) >= 5 + (k is None)
            line = [kind(v) for v in null(R)]
            blocked = not line or line == [(0, 0)]
            if not blocked:
                # Certify every apparent exception, not just the one used.
                assert k is not None and line == [(1, 0)]
                v = next(null(R))
                candidate = [(a - b) % p for a, b in zip(base, v)]
                assert pf6(candidate) == 0
                ledger = Counter()
                ledger["cancellations"] = []
                exact(N, j, (k,), candidate, ledger)
                assert not ledger["cancellations"]
            hist[k is not None, len(R), blocked] += 1
    print("rank tests", mask, hist, flush=True)
    assert sum(hist.values()) == 8400 and hist[False, 6, True] == 420
    return 1 if hist[True, 5, False] else 2


def test():
    for old in (1, 2):
        H = force((1, 2, 3), old)
        cost = lower(H, 2)
        value, width = measure(H, 2, detail=True)
        assert width == cost == old
        assert value == (1 if old == 1 else -1)


def predict(H, q):
    # No old word or truth bit. Both attempts start from the public
    # seven clauses and the measured mask.
    answer, _ = measure(H, q)
    return answer


if __name__ == "__main__":
    test()
    for old in (1, 2):
        gc.disable()
        try:
            signed(old, extra=predict)
        finally:
            gc.enable()
            gc.collect()
