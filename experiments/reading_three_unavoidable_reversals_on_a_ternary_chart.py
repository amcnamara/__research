"""Test a single signed reading against every minimum three-link switching."""

from collections import defaultdict
from itertools import combinations, product

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_signed_ternary_square_witness import C, I
from extending_a_prescribed_ternary_colour_along_opposite_pairs import ALLOWED
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def three(A, N):
    T = []

    def emit(u, v, p):
        e = len(T) // 3
        T.extend((3 * u + i, 3 * v + p[i], e) for i in range(3))

    for u in range(len(A)):
        v = A.index(u)
        emit(
            u,
            v,
            [(v % 2 + (1 - 2 * int(u in N)) * (x - 2 * (u % 2))) % 3 for x in range(3)],
        )
    for k in range(len(A) // 2):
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
    if any(mark ^ x in by for x in col.values()):
        return
    for g, h in combinations(sorted(col), 2):
        for k in by.get(mark ^ col[g] ^ col[h], ()):
            if k <= h:
                continue
            gauge = [1] * len(P)
            for a in order[1:]:
                j = parent[a]
                gauge[a] = (
                    gauge[ends[j] ^ a] * sign[j] * (-1 if j in (g, h, k) else 1) % 3
                )
            assert all(
                gauge[i] * gauge[i ^ ends[j]] * sign[j] % 3
                == (2 if j in (g, h, k) else 1)
                for i, R in enumerate(P)
                for j in R
            )
            yield (g, h, k), gauge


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
    switches = list(reversals(P, sign))
    U = set().union(*(set(N) for N, _ in switches))
    for N, gauge in switches:
        if not v:
            yield rows, center, None
            return
        factor = {j: gauge[i] * c % 3 for j, (i, c) in tail.items()}
        yield rows, center, (P, factor, N, e, factor[e] * v % 3, U, len(switches))


def options(R, N):
    out = []
    for state in ALLOWED:
        Y = {}
        for i, (j, x) in enumerate(zip(R, state)):
            t = (-x if i < 2 and j in N else x) % 3
            if j in Y and Y[j] != t:
                break
            Y[j] = t
        else:
            out.append(Y)
    return out


def legal(P, N, X):
    return all({j: X[j] for j in R} in options(R, N) for R in P)


def solve(P, N, e, v, log, *, union=None, cap=10):
    """If feasible prefer any solution which moves off an equal triple."""
    if union is None:
        union = set(N)
    all_rows = list(range(len(P)))
    local = [options(R, N) for R in P]
    boundary = set()
    table = {((), True): (1, {})}
    peak = width = 0
    while all_rows:
        i = min(
            all_rows,
            key=lambda i: (
                len(boundary.symmetric_difference(set(P[i]))),
                e not in P[i],
                i,
            ),
        )
        all_rows.remove(i)
        B = boundary.copy()
        for j in P[i]:
            B.symmetric_difference_update([j])
        if len(B) > cap:
            return None
        before, after = sorted(boundary), sorted(B)
        tmp = {}
        for (key, good), (count, W) in table.items():
            X = dict(zip(before, key))
            for Y in local[i]:
                if e in Y and Y[e] != v:
                    continue
                if any(j in X and t != X[j] for j, t in Y.items()):
                    continue
                key2 = tuple(Y[j] if j in Y else X[j] for j in after)
                good2 = good and all(t or j not in union for j, t in Y.items())
                idx = (key2, good2)
                if idx in tmp:
                    k, R = tmp[idx]
                    tmp[idx] = (k + count, R)
                else:
                    tmp[idx] = (count, W | Y)
        table = tmp
        boundary = B
        peak = max(peak, len(table))
        width = max(width, len(B))
    assert not boundary
    count = [table.get(((), b), (0, None))[0] for b in (False, True)]
    log.append(("conditional", width, peak, *count))
    for b in (False, True):
        if count[b]:
            return table[(), b][1]
    return False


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
                P, sc, N, e, v, U, count = H
                log.append(("signed", len(P), N, e, v, len(U), count))
                if backend is solve:
                    X = solve(P, N, e, v, log, union=U)
                else:
                    X = backend(P, N, e, v, log)
                if X is None:
                    continue
                if X is False:
                    return False
                assert X[e] == v and legal(P, N, X)
                forced = all(X[i] for i in U)
                log.append(("tails", tuple(X[i] for i in N), forced))
                if not forced:
                    signs = {j: 1 + (j in N) for j in X}
                    owner = {j: i for i, R in enumerate(P) for j in R[2:]}
                    for other, gauge in reversals(P, signs):
                        if not all(X[j] for j in other):
                            Z = {j: gauge[owner[j]] * X[j] % 3 for j in X}
                            assert legal(P, other, Z)
                            log.append(("zero", other, tuple(Z[j] for j in other)))
                            break
                    else:
                        raise AssertionError("no representative with the promised zero")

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
