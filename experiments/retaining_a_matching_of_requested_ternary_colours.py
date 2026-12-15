"""Complete an alternating matching by a cyclic table on nine states.

The input is the signed formula and actual requested rare literals.
A failed chart test declines. False certifies impossibility.
"""

from functools import cache
from itertools import product

from retaining_one_ternary_reading_while_choosing_another import (
    f,
    frames,
    legal,
    order,
    partitions,
    positive,
)

trits = range(3)
pairs = tuple(product(trits, repeat=2))


def cell(x, y, z, w):
    return (x + y - z - w) % 3 == 0 and (x == y or z == w)


@cache
def step(u, v, d, p, q):
    # Incoming horizontal values x,y before the respective shifts.
    # The middle value b is fixed by the first horizontal output.
    table = {}
    for x, y in pairs:
        T = []
        for X in trits:
            b = (x + u + p - X) % 3
            Y = (y + v + b + d - q) % 3
            if cell((x + u) % 3, p, X, b) and cell((y + v) % 3, (b + d) % 3, Y, q):
                T.append(((X, Y), b))
        table[x, y] = T
    return table


def close(cycle, U, k, d, A):
    n = len(U)
    live = {(a, a) for a in pairs}
    parents = []
    for i in cycle:
        bottom, top = (i - k - 1) % n, (i - 1) % n
        e = U[(i - k) % n][0]
        q = U[(i + k) % n][0]
        T = step(d[U[bottom][1]], d[U[top][1]], d[U[i][0]], (A[e] + d[e]) % 3, A[q])
        back = {}
        for a, r in sorted(live):
            for t, b in T[r]:
                back.setdefault((a, t), (r, b))
        parents.append(back)
        live = back
        if not live:
            return False
    t = next((r for r in pairs if (r, r) in live), None)
    if t is None:
        return False
    r = t
    for i, B in zip(cycle[::-1], parents[::-1]):
        A[U[i][1]], A[U[(i + k) % n][1]] = r
        r, A[U[i][0]] = B[t, r]
    assert r == t
    return True


def solve(U, k, d, g, h, S, fixed, log, cap=1):
    """Solve in the rejoined coordinates Y subject to Y_g+Y_h=-S."""
    n = len(U)
    if n % 2 or k % 2 == 0 or not fixed:
        return
    parity = next(
        (a for a in (0, 1) if set(fixed) | {g, h} <= {U[i][0] for i in range(a, n, 2)}),
        None,
    )
    if parity is None:
        return
    pins = {U[i][0] for i in range(parity, n, 2)}
    missing = sorted(pins - {g, h} - fixed.keys())
    if len(missing) > cap:
        return
    used = set()
    circles = []
    for i in range(1 - parity, n, 2):
        if i in used:
            continue
        a = i
        V = []
        while a not in used:
            V.append(a)
            used.add(a)
            a = (a + k + 1) % n
        assert a == i
        circles.append(V)
    log.append((k, len(pins), len(missing), tuple(map(len, circles))))
    for t in trits:
        if (g in fixed and fixed[g] != t) or (h in fixed and (fixed[h] + t + S) % 3):
            continue
        for v in product(trits, repeat=len(missing)):
            A = fixed | {g: t, h: (-S - t) % 3} | dict(zip(missing, v))
            if all(close(V, U, k, d, A) for V in circles):
                assert len(A) == 2 * n and all(A[j] == x for j, x in fixed.items())
                return A
    return False


def read(C, J, log=None, cap=1, *, backend=solve):
    if not J:
        return
    if log is None:
        log = []
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    if not set(J) <= rare.keys():
        return
    G = f.identify(M.triples, parallel=True)
    if not G:
        return
    sides, E = G
    for V in partitions(sides, E):
        num, D = frames(E, V)
        if not num:
            continue
        for rows, P, form, d, e, g, h, S, v in positive(E, D, rare[J[0]]):
            idx = order(P)
            if idx is None:
                continue
            k, U = idx
            links = {
                label: (j, (a * x + b) % 3)
                for j, (a, b) in form.items()
                for (x, y), label in E[j][2].items()
            }
            if any(rare[l] not in links for l in J):
                continue
            fixed = dict(links[rare[l]] for l in J)
            if len(fixed) != len(J):
                continue
            Y = backend(U, k - 1, d, g, h, S, fixed, log, cap)
            if Y is None:
                continue
            if Y is False:
                return False
            assert legal(P, d, Y) and (S + Y[g] + Y[h]) % 3 == 0
            sol = f.total(
                f.L(0), *(f.L(j + 1, a * (Y[j] - b)) for j, (a, b) in form.items())
            )
            W = M.old_word(f.lift(E, D, rows, sol), pay=False)
            assert all(W[abs(l)] == int(l > 0) for l in J)
            return W
