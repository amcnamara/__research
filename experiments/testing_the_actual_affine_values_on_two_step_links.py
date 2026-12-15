"""Exact affine image in a rejoined positive chart on short and long links.

The input consists of cells (incoming pair, outgoing pair) and a dictionary
of head offsets. The top-level solver is a callback on the acquired chart.
"""

from reading_a_ternary_sum_along_a_cycle_of_short_and_long_links import cycle


def chart(U, delta, t):
    alpha, beta = zip(*[(delta[a] % 3, delta[b] % 3) for a, b in U])
    if (sum(alpha) + sum(beta)) % 3:
        return
    n = len(U)
    T = [t]
    for i in range(1, n):
        T.append((T[-1] + alpha[i - 1] + beta[i - 2]) % 3)
    # Clause j uses d_j on its left and d_(j+1) on its right.
    L = [(T[(j + 1) % n] + beta[j - 1]) % 3 for j in range(n)]
    R = [-T[(j + 1) % n] % 3 for j in range(n)]
    return T, L, R


def word(U, delta, T, d):
    assert sum(d) % 3 == 0
    b = [0]
    for v in d[1:]:
        b.append((b[-1] + v) % 3)
    X = {}
    for i, (a, q) in enumerate(U):
        X[q] = b[i]
        X[a] = (T[i] - b[i] - b[i - 1]) % 3
    for i, (a, q) in enumerate(U):
        x, y = U[i - 1][0], U[i - 2][1]
        u, v = (X[x] + delta[x]) % 3, (X[y] + delta[y]) % 3
        assert (X[a] + X[q] - u - v) % 3 == 0 and (u == v or X[a] == X[q])
    return X


def fluxes(U, delta):
    """All feasible fluxes and one actual representative per flux."""
    n = len(U)
    for t in range(3):
        C = chart(U, delta, t)
        if C is None:
            return
        T, L, R = C
        j = next((i for i in range(n) if L[i] == R[i - 1]), None)
        if j is not None:
            d = R[-1:] + R[:-1]
            # Sharing d_j at two vertices frees d_(j+1).
            d[(j + 1) % n] = (d[(j + 1) % n] - sum(d)) % 3
            mode = ("shared", j)
        elif not sum(L) % 3:
            d = L
            mode = ("left",)
        elif not sum(R) % 3:
            d = R[-1:] + R[:-1]
            mode = ("right",)
        else:
            continue
        yield T, word(U, delta, T, d), mode


def states(L, R, w):
    """For each weighted difference sum give one zero-total list of jumps."""
    history = [{(x, x, x, (w[0] * x) % 3): None for x in range(3)}]
    for j in range(1, len(L)):
        stage = {}
        for key in history[-1]:
            x, y, s, h = key
            for v in range(3):
                if y == L[j - 1] or v == R[j - 1]:
                    stage[x, v, (s + v) % 3, (h + w[j] * v) % 3] = key
        history.append(stage)
    seen = set()
    for key in history[-1]:
        x, y, s, h = key
        if s or h in seen or (y != L[-1] and x != R[-1]):
            continue
        seen.add(h)
        d = []
        for stage in reversed(history):
            d.append(key[1])
            key = stage[key]
        yield h, d[::-1]


def image(U, delta, coeff):
    """Exact set for any translation-invariant row. Include a witness per value."""
    if sum(coeff.values()) % 3:
        raise ValueError("row must kill translation")
    A = [coeff.get(a, 0) for a, q in U]
    B = [coeff.get(q, 0) for a, q in U]
    n = len(U)
    w = [0] * n
    for j in range(n - 1, 0, -1):
        w[j] = (w[(j + 1) % n] + B[j] - A[j] - A[(j + 1) % n]) % 3
    ans = {}
    for t in range(3):
        C = chart(U, delta, t)
        if C is None:
            break
        T, L, R = C
        u = sum(x * y for x, y in zip(T, A))
        for h, d in states(L, R, w):
            a = (h + u) % 3
            if a in ans:
                continue
            X = word(U, delta, T, d)
            assert sum(X[i] * c for i, c in coeff.items()) % 3 == a
            ans[a] = X
    return ans


def solve(P, delta, e, g, h, t, log):
    """On the rejoined chart test exactly the requested three-tail sum."""
    from collections import Counter

    U = cycle(P)
    if U is None:
        return
    n = len(U)
    if e != g and e != h:
        J = {e, g, h}
        for i, (a, q) in enumerate(U):
            if J == {a, q, U[i - 1][1]}:
                W = {T[i]: (X, m) for T, X, m in fluxes(U, delta)}
                log.append(("flux", n, i, sorted((j, m) for j, (_, m) in W.items())))
                return W[t][0] if t in W else False
    W = image(U, delta, Counter((e, g, h)))
    log.append(("jump", n, sorted(W)))
    return W.get(t, False)
