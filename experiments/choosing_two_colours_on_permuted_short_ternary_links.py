"""Keep both exterior trits after three changes to the arrival order."""

from functools import lru_cache
from itertools import product

from varying_one_affine_reading_after_permuting_distant_heads import acquire, legal


def path(H, data, j, f, x, y, names):
    """Keep the latest long reading, both boundary tests and every partial sum."""
    S, _, m, U = H[:4]
    C, A, D, _ = data[j]
    L = m[j]
    Z = {(x, None, (0,) * len(next(iter(names.values()))), None): None}
    for i in range(1, L + 1):
        a, b = U[(S[j - 1] + 1 + i) % len(U)]
        Y = {}
        for (p, left, acc, ok), hist in Z.items():
            for r in range(3) if i < L else (y,):
                on = (p - r - f - D[i - 1]) % 3 == 0
                if i > 1 and not (ok or on):
                    continue
                z = (f + C[i] - p - r) % 3

                sign = (r - p - f - A[i]) % 3 == 0
                Y[
                    r,
                    on if i == 1 else left,
                    tuple(
                        (u + dx * z + ex * r) % 3
                        for u, dx, ex in zip(acc, names[a], names[b])
                    ),
                    sign,
                ] = (hist, (a, z), (b, r))
        Z = Y
    tables = []
    for (p, l, w, r), history in Z.items():
        ids = []
        while history is not None:
            history, short, long = history
            ids.extend((short, long))
        tables.append((l, r, w, ids))
    return tables


def combine(H, data, query, g, h):
    """Enumerate three fluxes. A common translation makes the first seam zero."""
    _, Q, _, U = H[:4]
    if Q != [1, 2, 0]:
        return
    names = {a: tuple((e, g, h).count(a) for e in query) for R in U for a in R}

    @lru_cache(None)
    def piece(j, f, x, y):
        return path(H, data, j, f, x, y, names)

    ans = {}
    for t in product(range(3), repeat=3):
        u = [0]
        for j in range(2):
            u.append((u[-1] + t[j - 1] - t[j] - data[j][0][-1]) % 3)
        for q in product(*(piece(j, t[j], u[j - 1], u[j]) for j in range(3))):
            if any(not (q[i][1] or q[i - 1][0]) for i in range(3)):
                continue
            w = tuple(sum(v[2][k] for v in q) % 3 for k in range(len(query)))
            if w not in ans:
                ans[w] = dict(a for v in q for a in v[3])
            if len(ans) == 3 ** len(query):
                return ans
    return ans


def method(P, delta, query, g, h, log, *, require_pattern=False):
    """Exact backend for the two-literal reader on the three marked stretches."""
    got = acquire(P, delta)
    if got is None:
        return
    _, d, H, data, rev = got
    if H[1] != [1, 2, 0] or min(H[2]) < 7:
        return
    ans = recognize(H, d, query, g, h, log) if len(query) == 2 else None
    if ans is None:
        if require_pattern:
            return
        ans = combine(H, data, query, g, h)
    log.append(("three", H[:3], rev))
    out = {}
    for Y in ans.values():
        X = {i: (v - delta[i]) % 3 for i, v in Y.items()} if rev else Y
        assert legal(P, delta, X)
        out[tuple((X[j] + X[g] + X[h]) % 3 for j in query)] = X
    assert len(out) == len(ans)
    return out


def shared(P, delta, query, g, h, log):
    """Prefer the explicit common patterns. The recovered bipartition can flip."""
    for rev in (False, True):
        B = [(c, d, a, b) for a, b, c, d in P] if rev else P
        D = {i: -v % 3 for i, v in delta.items()} if rev else delta
        ans = method(B, D, query, g, h, log, require_pattern=True)
        if ans is None:
            continue
        log.append(("transpose", rev))
        if not rev:
            return ans
        out = {}
        for Y in ans.values():
            X = {i: (v - delta[i]) % 3 for i, v in Y.items()}
            assert legal(P, delta, X)
            out[tuple((X[j] + X[g] + X[h]) % 3 for j in query)] = X
        assert len(ans) == len(out)
        return out


def marks(k, s):
    return [3 * k - 2 + int(s >= 1), 9 * k + 1 + int(s == 2), 15 * k + 3 + int(s >= 1)]


def pattern(k, s, mode, x, y):
    # u[j] is the final long reading in stretch j.
    n = 18 * k + 7
    S = marks(k, s)
    t = [y, 2, 2]
    if mode == "diagonal":
        t[1] = (y - 1) % 3
    if mode == "point":
        t = [1, 1, 1]
    u = [0, (t[2] - t[0]) % 3, (t[2] - t[1]) % 3]
    X = {}
    for j in range(3):
        m = (S[j] - S[j - 1]) % n
        if mode == "point":
            jumps = [0] * m
        elif mode == "diagonal" and j < 2:
            jumps = [(y - 2 if j else -y) % 3] * m
        else:
            fix = 2
            jumps = [1] * m
            if j == 0 and mode == "minus":
                jumps = [(y - 1) % 3] * m
                fix = m - 1
            elif j == 0 and (mode != "row" or y == 0):
                jumps = [-y % 3] * m
                fix = 0
            elif j == 1 and mode in ("row", "plane"):
                jumps[-1 - (s == 2)] = (x + X[2 * n - 1] - (0 if s == 2 else 1)) % 3
            jumps[fix] = (u[j] - u[j - 1] - sum(jumps) + jumps[fix]) % 3
        b = u[j - 1]
        for l, d in enumerate(jumps):
            i = (S[j - 1] + 2 + l) % n
            p = b
            b = (b + d) % 3
            X[2 * i] = (t[j] - p - b) % 3
            X[2 * i + 1] = b
        assert b == u[j]
    assert ((X[n - 3] + X[0] + X[1]) % 3, (X[2 * n - 1] + X[0] + X[1]) % 3) == (x, y)
    return X


def plan(k, s):
    if s == 2:
        yield {
            (x, y): pattern(k, s, "plane", x, y) for x, y in product(range(3), repeat=2)
        }
        return
    for y in (0, 2):
        yield {(x, y): pattern(k, s, "row", x, y) for x in range(3)}
    if s == 0:
        yield {(2, 1): pattern(k, s, "point", 2, 1)}
        return
    for mode, a, c in (("minus", 2, 0), ("diagonal", 1, 2), ("back", 2, 2)):
        yield {
            ((a * y + c) % 3, y): pattern(k, s, mode, (a * y + c) % 3, y)
            for y in range(3)
        }


def recognize(H, d, queries, g, h, log):
    """Recover the three special placements by named differences on the tour."""
    S, _, _, U = H[:4]
    n = len(U)
    k, r = divmod(n - 7, 18)
    if r or k < 1:
        return
    i = next((i for i, v in enumerate(U) if set(v) == {g, h}), None)
    if i is None:
        return
    A = U[i:] + U[:i]
    names = [a for ab in A for a in ab]
    if {names[n - 3], names[2 * n - 1]} != set(queries):
        return
    s = next(
        (s for s in range(3) if marks(k, s) == sorted((v - i) % n for v in S)), None
    )
    if s is None:
        return
    # Determine vertex translations by differences between the two arrivals.
    M = marks(k, s)
    move = {v: (w + 2) % n for v, w in zip(M, M[1:] + M[:1])}
    for a in (1, 2):
        b = [0]
        for j in range(n - 1):
            b.append((b[-1] + d[A[j][1]] - d[A[j + 1][0]] + 2 * a) % 3)
        if all(
            (
                d[v]
                - a * (1 - 2 * w)
                - b[move.get((j + w - 1) % n, (j + 1 + w) % n)]
                + b[j]
            )
            % 3
            == 0
            for j, pair in enumerate(A)
            for w, v in enumerate(pair)
        ):
            break
    else:
        return
    out = {}
    for i, table in enumerate(plan(k, s)):
        for X in table.values():
            Y = {e: (a * X[j] + b[j // 2]) % 3 for j, e in enumerate(names)}
            out[tuple((Y[z] + Y[g] + Y[h]) % 3 for z in queries)] = Y
    log.append(("patterns", s, i + 1))
    return out
