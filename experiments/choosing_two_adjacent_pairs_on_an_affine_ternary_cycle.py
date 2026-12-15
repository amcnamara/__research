"""Two pairs of adjacent sites. One admits motion and one makes it possible.

The relative order is reconstructed after rejoining. No terminal readings or
chart hints enter the public read. None denotes a decline.
"""

from collections import Counter

import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_a_ternary_arc_without_a_common_centre import legal
from reading_a_ternary_arc_without_a_common_centre import read as acquire
from reading_a_ternary_arc_without_a_common_centre import solve as bounded
from spanning_ternary_flows_on_a_single_circulant_tour import order


def response(k, M):
    a = [0] * (k - 1) + [1]
    s = 1
    for j in range(M + 1):
        yield (s - a[j]) % 3
        v = s % 3
        s += v - a[j]
        a.append(v)


def sensors(U, k, coeff):
    """Read the homogeneous word with z_i=z_(i+1)=1."""
    w = [coeff.get(a, 0) - coeff.get(b, 0) for a, b in U]
    t = sum(w[-k:])
    d = []
    for i, (a, b) in enumerate(U):
        d.append((coeff.get(a, 0) + t) % 3)
        t += w[i] - w[i - k]
    return [(v + d[(i + 1) % len(U)]) % 3 for i, v in enumerate(d)]


def impose(U, k, delta, s, e, g, h, t, *, all_rows=False):
    A = []
    for i, (a, b) in enumerate(U):
        x, y = U[i - k][0], U[i - k - 1][1]
        u = f.plus(f.L(x + 1), f.L(0, delta[x]))
        v = f.plus(f.L(y + 1), f.L(0, delta[y]))
        p, q = f.L(a + 1), f.L(b + 1)
        A.append(f.total(u, v, p[::-1], q[::-1]))
        # F is departure equality, B is arrival equality.
        if i == 0 or i == s + 1 or 2 <= i < s:
            A.append(f.plus(p, q[::-1]))
        else:
            A.append(f.plus(u, v[::-1]))
    if all_rows:
        return A
    A.append(f.total(*(f.L(j + 1) for j in (e, g, h)), f.L(0, -t)))
    W = f.solution(A)
    if W:
        return {j: f.value(f.L(j + 1), W) for pair in U for j in pair}


def solve(P, delta, e, g, h, t, log):
    D = order(P)
    if D is None:
        return
    d, V = D
    n = len(P)
    k = d - 1
    M = n - 2 * k - 4
    if M < 0:
        return
    gain = sensors(V, k, Counter((e, g, h)))
    charge = sensors(V, k, delta)
    r = list(response(k, M))
    for i, x in enumerate(gain):
        if not x:
            continue
        for j in range(M + 1):
            s = k + 2 + j
            if r[j] == r[M - j] or charge[(i + s) % n]:
                continue
            U = V[i:] + V[:i]
            X = impose(U, k, delta, s, e, g, h, t)
            assert X and legal(P, delta, X) and (X[e] + X[g] + X[h]) % 3 == t
            log.append(("pair", k, n, i, s, r[j], r[M - j]))
            return X


def combined(P, delta, e, g, h, t, log):
    X = solve(P, delta, e, g, h, t, log)
    if X is not None:
        return X
    return bounded(P, delta, e, g, h, t, log)


def read(C, literal, log=None):
    return acquire(C, literal, log, backend=combined)
