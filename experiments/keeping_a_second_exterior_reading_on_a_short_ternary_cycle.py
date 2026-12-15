"""All nine outcomes of two original requests, over F3 on two positive steps."""

from collections import Counter, defaultdict

from reading_a_ternary_arc_without_a_common_centre import (
    f,
    frames,
    legal,
    partitions,
    reversals,
)
from reading_a_ternary_sum_along_a_cycle_of_short_and_long_links import cycle
from testing_the_actual_affine_values_on_two_step_links import chart, word


def coeff(U, c):
    A, B = zip(*[(c[a], c[b]) for a, b in U])
    w = [0] * len(U)
    for i in range(len(U) - 1, 0, -1):
        w[i] = (w[(i + 1) % len(U)] + B[i] - A[i] - A[(i + 1) % len(U)]) % 3
    return A, w


def markers(points, weights):
    """A circular subsequence free/shared/free/shared/free/shared."""
    for first in (0, 1):
        prefix = [{} for _ in range(7)]
        prefix[0][()] = ()
        for j, (point, w) in enumerate(zip(points, weights)):
            for m in range(5, -1, -1):
                shared = (m + first) % 2
                if shared and w:
                    continue
                for key, sites in prefix[m].items():
                    extra = key
                    if not shared:
                        if point in key:
                            continue
                        if len(key) == 2:
                            (a, b), (c, d) = key
                            u, v = point
                            if ((c - a) * (v - b) - (d - b) * (u - a)) % 3 == 0:
                                continue
                            extra = ()
                        else:
                            extra = key + (point,)
                    prefix[m + 1].setdefault(extra, sites + (j,))
                if prefix[6]:
                    positions = next(iter(prefix[6].values()))
                    return positions[first:] + positions[:first]


def plane(U, delta, queries, g, h):
    n = len(U)
    points = list(zip(*(coeff(U, Counter((e, g, h)))[1] for e in queries)))
    for t in range(3):
        T, L, _ = chart(U, delta, t)
        W = [(l + a) % 3 for l, a in zip(L, T)]
        sites = markers(points, W)
        if sites is None:
            continue
        u = [0] * n
        for j, m in enumerate(sites[1::2]):
            i = (m + 1) % n
            while i != sites[(2 * j + 2) % 6]:
                u[i] = W[i]
                i = (i + 1) % n
        s = (sum(T) - sum(u)) % 3
        ans = {}
        for x in range(3):
            for y in range(3):
                a, b, c = sites[::2]
                u[a], u[b], u[c] = x, y, (s - x - y) % 3
                X = word(U, delta, T, [(r - a) % 3 for r, a in zip(u, T)])
                ans[tuple((X[e] + X[g] + X[h]) % 3 for e in queries)] = X
        assert len(ans) == 9
        return ans


def joint(U, delta, queries, g, h):
    (A, p), (B, q) = [coeff(U, Counter((e, g, h))) for e in queries]
    out = {}
    for t in range(3):
        T, L, R = chart(U, delta, t)
        u = sum(a * b for a, b in zip(A, T))
        v = sum(a * b for a, b in zip(B, T))
        # Preserve the first jump, latest jump, total and both measurements.
        hist = [{(x, x, x, u % 3, v % 3): None for x in range(3)}]
        for i in range(1, len(U)):
            nxt = {}
            for key in hist[-1]:
                x, y, s, a, b = key
                for z in range(3):
                    if y == L[i - 1] or z == R[i - 1]:
                        nxt[
                            x, z, (s + z) % 3, (a + p[i] * z) % 3, (b + q[i] * z) % 3
                        ] = key
            hist.append(nxt)
        for key in hist[-1]:
            x, y, s, a, b = key
            if s or (y != L[-1] and x != R[-1]) or (a, b) in out:
                continue
            d = []
            for step in reversed(hist):
                d.append(key[1])
                key = step[key]
            X = word(U, delta, T, d[::-1])
            assert tuple((X[e] + X[g] + X[h]) % 3 for e in queries) == (a, b)
            out[a, b] = X
    return out


# Gauge calculation of bfc9c1577, admitting centred cases as well.
def positive(E, D, request):
    rows = list(f.port_rows(E, D))
    P = [v for _, v, _ in D]
    sign = defaultdict(lambda: 1)
    tail = {}
    head = {}
    for i, (R, row) in enumerate(zip(P, rows)):
        for p, (j, a) in enumerate(zip(R, row)):
            r = f.value(f.L(j + 1), a)
            s = (f.value(f.L(0), a) - (0, 1, 0, 2)[p]) % 3
            assert r
            sign[j] = sign[j] * r % 3
            (tail if p >= 2 else head)[j] = (i, r, s)
    need = None
    for j in tail:
        for (x, y), label in E[j][2].items():
            if label == request:
                need = j, x
    if need is None:
        return
    e, x = need
    for g, h, gauge in reversals(P, sign):
        # Y_j = a_j * raw_j + b_j at the outgoing square.
        form = {
            j: (r * gauge[i] % 3, s * gauge[i] % 3) for j, (i, r, s) in tail.items()
        }
        c = {
            j: (s * gauge[i] - (1 - 2 * (j in (g, h))) * form[j][1]) % 3
            for j, (i, _, s) in head.items()
        }
        v = (form[e][0] * x + form[e][1]) % 3
        S = sum(c.values()) % 3
        swap = {g: h, h: g}
        Q = [(swap.get(x, x), swap.get(y, y), z, t) for x, y, z, t in P]
        delta = dict(c)
        delta[g], delta[h] = (S + c[h]) % 3, (S + c[g]) % 3
        assert sum(delta.values()) % 3 == 0
        yield rows, Q, form, delta, e, g, h, S, v


def read(C, literals, log=None, *, try_plane=False, backend=None):
    if log is None:
        log = []
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return None
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    if len(literals) != 2 or any(j not in rare for j in literals):
        return None
    graph = f.identify(M.triples, parallel=True)
    if not graph:
        return None
    sides, E = graph
    for cells in partitions(sides, E):
        num, D = frames(E, cells)
        if not num:
            continue
        for rows, P, form, delta, e, g, h, S, v in positive(E, D, rare[literals[0]]):
            U = cycle(P) if backend is None else None
            if backend is None and U is None:
                continue
            hit = next(
                (
                    (j, x)
                    for j in form
                    for (x, y), idx in E[j][2].items()
                    if idx == rare[literals[1]]
                ),
                None,
            )
            if hit is None:
                continue
            r, x = hit
            w = (form[r][0] * x + form[r][1]) % 3
            if backend is None:
                data = plane(U, delta, (e, r), g, h) if try_plane else None
                if try_plane:
                    log.append(("affine", bool(data)))
                if not data:
                    data = joint(U, delta, (e, r), g, h)
            else:
                # A backend either declines or returns the entire joint image.
                data = backend(P, delta, (e, r), g, h, log)
                if data is None:
                    continue
            log.append((len(P), len(data), e, r, g, h))
            X = data.get(((v - S) % 3, (w - S) % 3))
            if X is None:
                return False
            k = (S + X[g] + X[h]) % 3
            Z = {j: (u + k) % 3 for j, u in X.items()}
            assert Z[e] == v and Z[r] == w and legal(P, delta, Z)
            answer = f.total(
                f.L(0), *(f.L(j + 1, a * (Z[j] - b)) for j, (a, b) in form.items())
            )
            J = f.lift(E, D, rows, answer)
            assert all(rare[q] in J for q in literals)
            W = M.old_word(J, pay=False)
            assert all(W[abs(q)] == int(q > 0) for q in literals)
            assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
            return W
    return None
