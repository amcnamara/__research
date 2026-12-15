"""Construct actual words spanning the ternary circulation space on a circulant."""

from reading_a_ternary_arc_when_two_negative_links_cancel import normalize
from reading_a_ternary_arc_when_two_negative_links_cancel import read as acquire
from reading_a_ternary_arc_when_two_negative_links_cancel import solve as earlier
from separating_ternary_arcs_by_the_parity_of_crossing_chords import tour


def order(P):
    T = tour(P)
    if T is None:
        return
    W, _ = T
    n = len(P)
    L = W[::2]
    head = {e: i for i, R in enumerate(P) for e in R[:2]}
    for direction in (1, -1):
        V = [L[i * direction] for i in range(n)]
        offset = {v: i for i, v in enumerate(V)}
        d = max(offset[head[j]] for j in P[V[0]][2:])
        if not 3 <= d <= (n - 1) // 2:
            continue
        U = []
        for i, u in enumerate(V):
            E = {(offset[head[j]] - i) % n: j for j in P[u][2:]}
            if set(E) != {d - 1, d}:
                break
            U.append((E[d - 1], E[d]))
        if len(U) == n:
            return d, U


def extra(n, d):
    """The one extra zero-flux vector needed at even order."""
    if d >= 4:
        return [1, 1, 2, 1]
    if n == 8:
        return [0, 1, 0, 1, 2, 0, 2, 1]
    return [1, 0, 1, 2, 0, 2]


def flux(n, d):
    """The sum on step d plus the d-1 following vertex sums is one."""
    if d % 3 != 2:
        return [(d - 2) % 3] * n
    if n == 2 * d + 1:
        return [1] + [0] * (d - 2) + [2, 1, 2] + [0] * (d - 1)
    if (n, d) == (17, 5):
        return [1, 0, 0, 0, 2, 1, 0, 0, 2, 2] + [0] * 7
    m = n // (d + 1)
    q, r = divmod(n, m)
    assert d + 1 <= q <= q + bool(r) <= 2 * d - 2
    return [s for i in range(m) for s in [2, 2] + [0] * (q - 2 + (i < r))]


def parameters(n, d):
    assert 3 <= d and n >= 2 * d + 1
    for i in range(n):
        if n % 2 == 0 and i == n - 1:
            p = extra(n, d)
            yield p + [0] * (n - len(p)), 0
        else:
            p = [0] * n
            p[i] = p[(i + 1) % n] = 1
            yield p, 0
    yield flux(n, d), 1


def readings(U, d, p, c):
    n = len(p)
    X = {}
    w = sum(p[1:d])
    for i, (a, b) in enumerate(U):
        X[b] = (c - w) % 3
        X[a] = (p[i] - X[b]) % 3
        w += p[(i + d) % n] - p[(i + 1) % n]
    return X


def basis(P, data):
    d, U = data
    for p, c in parameters(len(P), d):
        X = readings(U, d, p, c)
        assert all(
            (X[x] + X[y] - X[z] - X[t]) % 3 == 0 and (X[x] == X[y] or X[z] == X[t])
            for x, y, z, t in P
        )
        yield X


def measurement(P, coeff, target, log=None):
    """A single linear query. False is a proof of impossibility in this class."""
    data = order(P)
    if data is None:
        return
    if target % 3 == 0:
        return {j: 0 for R in P for j in R[2:]}
    # Pull the query back to vertex sums by one cyclic window.
    d, U = data
    n = len(U)
    w = {j: 0 for R in U for j in R}
    for j, c in coeff:
        w[j] = (w[j] + c) % 3
    delta = [w[a] - w[b] for a, b in U]
    s = sum(delta[1 - d :])
    z = []
    for i, (a, b) in enumerate(U):
        z.append((w[a] + s) % 3)
        s += delta[i] - delta[i - d + 1]
    for i in range(n - (n % 2 == 0)):
        t = (z[i] + z[(i + 1) % n]) % 3
        if t:
            p = [0] * n
            p[i] = p[(i + 1) % n] = 1
            c = 0
            break
    else:
        if n % 2 == 0:
            p = extra(n, d)
            t = sum(a * b for a, b in zip(z, p)) % 3
            if t:
                p += [0] * (n - len(p))
                c = 0
                i = n - 1
        if not t:
            p = flux(n, d)
            t = (sum(a * b for a, b in zip(z, p)) - sum(delta)) % 3
            if not t:
                return False
            i, c = n, 1
    X = readings(U, d, p, c)
    assert sum(w[j] * x for j, x in X.items()) % 3 == t
    if log is not None:
        log.append(("shift", n, d, i))
    return {j: a * t * target % 3 for j, a in X.items()}


def solve(P, e, g, h, v, log):
    X = measurement(P, [(j, 1) for j in (e, g, h)], v, log)
    if X is None:
        return earlier(P, e, g, h, v, log)
    if X is False:
        return False
    return normalize(X, e, g, h, v)


def read(C, literal, log=None):
    return acquire(C, literal, log, backend=solve)
