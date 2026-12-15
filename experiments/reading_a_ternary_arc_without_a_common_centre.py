"""Rejoin two reversed links without assuming a common affine centre."""

from collections import defaultdict
from itertools import product

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_signed_ternary_square_witness import C, I
from reading_a_ternary_arc_when_two_negative_links_cancel import reversals
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def affine(B, N, c):
    T = []

    def emit(u, v, p):
        e = len(T) // 3
        T.extend((3 * u + i, 3 * v + p[i], e) for i in range(3))

    head = {u: v for v, u in enumerate(B)}
    for u in range(len(B)):
        v = head[u]
        emit(
            u,
            v,
            [
                (v % 2 + c.get(u, 0) + (-1 if u in N else 1) * (x - 2 * (u % 2))) % 3
                for x in range(3)
            ],
        )
    for k in range(len(B) // 2):
        for i, j in product(range(2), repeat=2):
            emit(2 * k + i, 2 * k + j, C if i == j == 0 else I)
    return T


def positive(E, D, request):
    rows = list(f.port_rows(E, D))
    eq, lines = f.equations(rows)
    if f.solution(eq + lines) is not None:
        return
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


def legal(P, delta, X):
    for a, b, c, d in P:
        x, y = (X[a] + delta[a]) % 3, (X[b] + delta[b]) % 3
        if (x + y - X[c] - X[d]) % 3 or (x != y and X[c] != X[d]):
            return False
    return True


def solve(P, delta, e, g, h, t, log, cap=10):
    # One representative per translation class, respecting the measurement.
    # Store one running trit, charged when an arc leaves its vertex.
    todo = list(range(len(P)))
    boundary = set()
    keep = {((), 0): {}}
    peak = width = 0
    while todo:
        i = min(
            todo,
            key=lambda i: (
                len(boundary.symmetric_difference(set(P[i]))),
                e not in P[i],
                i,
            ),
        )
        todo.remove(i)
        R = P[i]
        B = boundary.copy()
        for j in R:
            B.symmetric_difference_update([j])
        width = max(len(B), width)
        if width > cap:
            return None
        after = sorted(B)
        local = []
        for values in product(range(3), repeat=len(set(R))):
            Y = dict(zip(sorted(set(R)), values))
            if Y.get(g, 0) or not legal([R], delta, Y):
                continue
            z = sum(Y[j] for j in (e, g, h) if j in R[2:]) % 3
            local.append((Y, z))
        tmp = {}
        for (_, u), X in keep.items():
            for Y, z in local:
                if any(j in X and x != X[j] for j, x in Y.items()):
                    continue
                key = (tuple(Y[j] if j in Y else X[j] for j in after), (u + z) % 3)
                if key not in tmp:
                    tmp[key] = X | Y
        keep = tmp
        boundary = B
        peak = max(peak, len(keep))
    log.append(("values", width, peak, tuple(sorted(z for _, z in keep))))
    return keep.get(((), t), False)


def read(C, literal, log=None, backend=solve):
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
    if literal not in rare:
        return None
    graph = f.identify(M.triples, parallel=True)
    if not graph:
        return None
    sides, E = graph
    for cells in partitions(sides, E):
        num, D = frames(E, cells)
        if not num:
            continue
        for rows, P, form, delta, e, g, h, S, v in positive(E, D, rare[literal]):
            t = (v - S) % 3
            log.append(("affine", len(P), e, g, h, t, S))
            X = backend(P, delta, e, g, h, t, log)
            if X is None:
                continue
            if X is False:
                return False
            assert legal(P, delta, X) and (X[e] + X[g] + X[h]) % 3 == t
            k = (S + X[g] + X[h]) % 3
            Z = {j: (x + k) % 3 for j, x in X.items()}
            assert Z[e] == v and (Z[g] + Z[h] + S) % 3 == 0
            answer = f.total(
                f.L(0), *(f.L(j + 1, a * (Z[j] - b)) for j, (a, b) in form.items())
            )
            J = f.lift(E, D, rows, answer)
            assert rare[literal] in J
            W = M.old_word(J, pay=False)
            assert W[abs(literal)] == int(literal > 0)
            assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
            return W
    return None
