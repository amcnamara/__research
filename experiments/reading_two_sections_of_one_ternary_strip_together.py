"""Use two horizontal states at once when matching variables return far away."""

from functools import cache
from itertools import product
from math import gcd

from retaining_a_matching_of_requested_ternary_colours import (
    pairs,
    step,
)
from retaining_a_matching_of_requested_ternary_colours import read as acquire

trits = range(3)


def packet(U, k, g, h, fixed):
    n = len(U)
    L = n // 2
    if k % 2 == 0 or n % 2 or gcd(k + 1, n) != 2:
        return
    needed = fixed.keys() | {g, h}
    where = {a: i for i, (a, b) in enumerate(U)}
    if not needed <= where.keys() or any((where[e] - where[g]) % 2 for e in needed):
        return
    columns = [(where[g] - k + j * (k + 1)) % n for j in range(L)]
    s = k * pow((k + 1) // 2, -1, L) % L
    assert s and (s * (k + 1) - 2 * k) % n == 0
    Q = [U[(i + k) % n][0] for i in columns]
    return columns, Q, s


def interval(J, L, s):
    if not J:
        return 0, 0
    A = sorted(J)
    dist, j = max(((y - x) % L, y) for x, y in zip(A, A[1:] + A[:1]))
    w = L - dist + 1 if len(J) > 1 else 1
    if w <= min(s, L - s):
        return j, w


@cache
def unit(a, b):
    # Return the transitions in one column for each horizontal input.
    if a is None:
        return {i: ((i, None),) for i in pairs}
    u, v, d, p, q = a
    return step(u, v, d, b if p < 0 else p, b if q < 0 else q)


def paired(U, k, d, cols, Q, s, start, w, A):
    L = len(Q)
    n = len(U)
    cols = cols[start:] + cols[:start]
    Q = Q[start:] + Q[:start]

    def column(j):
        i = cols[j]
        a = Q[j - s]
        return (
            d[U[i - k - 1][1]],
            d[U[i - 1][1]],
            d[U[i][0]],
            ((A[a] + d[a]) % 3 if a in A else -1),
            A.get(Q[j], -1),
        )

    stages = []
    for t in range(max(s, L - s)):
        l = t if t < s else None
        r = t + s if t < L - s else None
        P = column(l) if l is not None else None
        R = column(r) if r is not None else None
        free = t < w and Q[t] not in A
        T = []
        for x in trits if free else (0,):
            T.append((x, unit(P, x), unit(R, (x + d[Q[t]]) % 3)))
        stages.append((l, r, T))
    for x, y in product(pairs, repeat=2):
        states = {(x, y)}
        path = []
        for l, r, T in stages:
            back = {}
            for a, b in sorted(states):
                for q, A0, A1 in T:
                    for v, e in A0[a]:
                        for z, h in A1[b]:
                            back.setdefault((v, z), ((a, b), q, e, h))
            if not back:
                break
            path.append(back)
            states = back
        else:
            key = y, x
            if key not in states:
                continue
            ans = A.copy()
            for (l, r, _), B in zip(stages[::-1], path[::-1]):
                old, q, e, h = B[key]
                if l is not None and l < w:
                    ans.setdefault(Q[l], q)
                for t, u, z in ((l, key[0], e), (r, key[1], h)):
                    if t is None:
                        continue
                    i = cols[t]
                    ans[U[i][0]] = z
                    ans[U[i][1]], ans[U[(i + k) % n][1]] = u
                key = old
            assert key == (x, y) and len(ans) == 2 * n
            return ans
    return False


def run(U, k, d, g, h, S, fixed, log, cap=1):
    P = packet(U, k, g, h, fixed)
    if P is None:
        return
    cols, Q, s = P
    L = len(Q)
    J = [j for j, e in enumerate(Q) if e not in fixed and e not in (g, h)]
    I = interval(J, L, s)
    if not I:
        return
    j, w = I
    log.append(("paired", L, s, len(J), j, w))
    for x in trits:
        if (g in fixed and fixed[g] != x) or (h in fixed and (fixed[h] + S + x) % 3):
            continue
        A = fixed | {g: x, h: (-S - x) % 3}
        V = paired(U, k, d, cols, Q, s, j, w, A)
        if V:
            return V
    return False


def read(C, J, log=None):
    return acquire(C, J, log, backend=run)
