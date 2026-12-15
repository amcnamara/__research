"""Recover two unavoidable reversals and read a single ternary link."""

from collections import defaultdict
from itertools import product

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_signed_ternary_square_witness import C, I
from choosing_a_ternary_arc_after_zeroing_an_alternating_circuit import circuits
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions
from separating_ternary_arcs_by_the_parity_of_crossing_chords import Chords, tour


def crossed(A, g, h):
    B = list(A)
    i, j = B.index(g), B.index(h)
    assert i != j
    B[i], B[j] = h, g
    return B


def cross(A, g, h):
    B = crossed(A, g, h)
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
                (v % 2 + (-1 if u in (g, h) else 1) * (x - 2 * (u % 2))) % 3
                for x in range(3)
            ],
        )
    for k in range(len(B) // 2):
        for i, j in product(range(2), repeat=2):
            emit(2 * k + i, 2 * k + j, C if i == j == 0 else I)
    return T


def reversals(P, sign):
    """Use the fundamental cycles, preserving parallel links and loops."""
    ends = defaultdict(int)
    for i, R in enumerate(P):
        for j in R:
            ends[j] ^= i
    parent = {0: None}
    order = [0]
    for a in order:
        for j in P[a]:
            b = a ^ ends[j]
            if b not in parent:
                order.append(b)
                parent[b] = j
    if len(order) != len(P):
        return
    tree = set(parent.values())
    col = {j: 0 if j in tree else 1 << i for i, j in enumerate(ends)}
    for a in order[:0:-1]:
        t = parent[a]
        for j in P[a]:
            if j != t:
                col[t] ^= col[j]
    mark = 0
    by = defaultdict(list)
    for j, v in col.items():
        if sign[j] == 2:
            mark ^= v
        by[v].append(j)
    if not mark or mark in by:
        return
    for g, x in col.items():
        for h in by.get(mark ^ x, ()):
            if h <= g:
                continue
            gauge = [1] * len(P)
            for a in order[1:]:
                j = parent[a]
                gauge[a] = gauge[ends[j] ^ a] * sign[j] * (-1 if j in (g, h) else 1) % 3
            assert all(
                gauge[i] * gauge[i ^ ends[j]] * sign[j] % 3 == (2 if j in (g, h) else 1)
                for i, R in enumerate(P)
                for j in R
            )
            yield g, h, gauge


def positive(E, D, request):
    rows = list(f.port_rows(E, D))
    eq, lines = f.equations(rows)
    center = f.solution(eq + lines)
    if center is None:
        return
    P = [v for _, v, _ in D]
    sign = defaultdict(lambda: 1)
    tail = {}
    for i, (R, row) in enumerate(zip(P, rows)):
        for p, (j, t) in enumerate(zip(R, row)):
            c = f.value(f.L(j + 1), t)
            assert c
            sign[j] = sign[j] * c % 3
            if p >= 2:
                tail[j] = i, c
    need = None
    for j in tail:
        for (x, y), label in E[j][2].items():
            if label == request:
                need = j, (x - f.value(f.L(j + 1), center)) % 3
    if need is None:
        return
    e, v = need
    for g, h, gauge in reversals(P, sign):
        if not v:
            yield rows, center, None
            return
        factor = {j: gauge[i] * c % 3 for j, (i, c) in tail.items()}
        swap = {g: h, h: g}
        Q = [(swap.get(x, x), swap.get(y, y), z, t) for x, y, z, t in P]
        yield rows, center, (Q, factor, e, g, h, factor[e] * v % 3)


def normalize(X, e, g, h, v):
    u = (X[g] + X[h]) % 3
    d = (X[e] + u) * v % 3
    if d:
        return {j: (x + u) * d % 3 for j, x in X.items()}


def solve(P, e, g, h, v, log):
    B = []
    L = []
    for R in P:
        x, y, z, t = (f.L(j + 1) for j in R)
        B.append(f.total(x, y, z[::-1], t[::-1]))
        L.append([f.plus(x, y[::-1]), f.plus(z, t[::-1])])
    B.append(f.total(*(f.L(j + 1) for j in (e, g, h)), f.L(0, -v)))
    if f.solution(B) is None:
        return False
    for Z in sorted(circuits(P), key=len, reverse=True):
        A = B + [f.L(j + 1) for j in sorted(Z)]
        if f.solution(A) is None:
            continue
        M = [line for R, pair in zip(P, L) if Z.isdisjoint(R) for line in pair]
        I, path = f.choose(A, M)
        if 2 * len(I) != len(M):
            continue
        sol = f.solution(A + [M[i] for i in I])
        assert sol
        log.append(("circuit", len(Z), len(I), len(path) - 1))
        return normalize(
            {j: f.value(f.L(j + 1), sol) for R in P for j in R[2:]}, e, g, h, v
        )
    T = tour(P)
    if T is not None:
        H = Chords(*T)
        for S in H.patterns(1):
            X = H.support(S)
            if X is not None:
                Y = normalize(X, e, g, h, v)
                if Y is not None:
                    log.append(("interval", len(S)))
                    return Y
    return None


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
        for rows, center, H in positive(E, D, rare[literal]):
            if H is None:
                answer = center
            else:
                P, sc, e, g, h, v = H
                log.append(("rejoined", len(P), e, g, h, v))
                X = backend(P, e, g, h, v, log)
                if X is None:
                    continue
                if X is False:
                    return False
                assert X[e] == v and (X[g] + X[h]) % 3 == 0
                assert all(
                    (X[x] + X[y] - X[z] - X[t]) % 3 == 0
                    and (X[x] == X[y] or X[z] == X[t])
                    for x, y, z, t in P
                )
                log.append(("tails", X[g], X[h]))
                answer = f.plus(
                    center, f.total(*(f.L(j + 1, sc[j] * x) for j, x in X.items()))
                )
            J = f.lift(E, D, rows, answer)
            assert rare[literal] in J
            W = M.old_word(J, pay=False)
            assert W[abs(literal)] == int(literal > 0)
            assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
            return W
    return None
