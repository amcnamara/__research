"""Use one homogeneous boundary condition to repair two specified readings."""

from collections import defaultdict
from itertools import product

import finding_a_cover_by_one_ternary_equation_per_square as f
from extending_a_prescribed_ternary_colour_along_opposite_pairs import ALLOWED
from reading_a_prescribed_arc_with_one_affine_four_terminal_piece import patches
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def positive(E, D, request):
    rows = list(f.port_rows(E, D))
    C, L = f.equations(rows)
    center = f.solution(C + L)
    if center is None:
        return
    P = [v for _, v, _ in D]
    arcs = {e: i for i, ports in enumerate(P) for e in ports[2:]}
    adj = defaultdict(list)
    for v, row in enumerate(rows):
        for r, e in zip(row, P[v]):
            adj[e].append((v, f.value(f.L(e + 1), r)))
    sign = {e: a * b % 3 for e, ((u, a), (v, b)) in adj.items()}
    need = None
    for e in arcs:
        for (x, y), i in E[e][2].items():
            if i == request:
                need = e, (x - f.value(f.L(e + 1), center)) % 3
    if need is None:
        return
    e, value = need
    if not value:
        yield rows, center, None
        return
    for g in sorted(arcs):
        gauge = {0: 1}
        Q = [0]
        for i in Q:
            for j in P[i]:
                if j == g:
                    continue
                u, v = adj[j]
                t = i ^ u[0] ^ v[0]
                if t not in gauge:
                    gauge[t] = sign[j] * gauge[i] % 3
                    Q.append(t)
        if len(gauge) != len(D):
            continue
        bad = [
            j
            for j, ((u, a), (v, b)) in adj.items()
            if (gauge[u] * a - gauge[v] * b) % 3
        ]
        if bad != [g]:
            continue
        factor = {j: gauge[u] * a % 3 for j, ((u, a), _) in adj.items()}
        # At g the two signs differ but the desired change is zero.
        yield rows, center, (P, factor, e, g, value * factor[e] % 3)
        return


def boundary(P, U):
    all_edges = [e for i in U for e in P[i]]
    both = {e for e in all_edges if all_edges.count(e) == 2}
    return tuple(sorted(set(all_edges) - both)), both


def table(P, U, rim):
    # Global translation lets the first reading be fixed at zero.
    order = []
    known = {rim[0]}
    for j in range(len(U)):
        i = max(
            sorted(set(U) - set(order)), key=lambda k: len(known.intersection(P[k]))
        )
        order.append(i)
        known.update(P[i])
    hits = {}

    def visit(j, X):
        if j == len(order):
            key = tuple(X[e] for e in rim)
            hits.setdefault(key, X)
            return
        R = P[order[j]]
        for vals in ALLOWED:
            if all(X.get(e, t) == t for e, t in zip(R, vals)):
                visit(j + 1, X | dict(zip(R, vals)))

    visit(0, {rim[0]: 0})
    return hits


def lift_table(T, rim, X):
    a = X[rim[0]]
    key = tuple((X[j] - a) % 3 for j in rim)
    for e, y in T[key].items():
        assert X.setdefault(e, (y + a) % 3) == (y + a) % 3


def conditions(T, rim, sgn):
    possible = [
        (0, *t)
        for t in product(range(3), repeat=5)
        if not sum(a * x for a, x in zip(sgn[1:], t)) % 3
    ]
    assert len(possible) == 81 and T.keys() <= set(possible)
    bad = [t for t in possible if t not in T]
    if not bad:
        yield []
        return
    # Eliminate the last coefficient by conservation, then determine
    # the first coefficient by translation invariance.
    for b in product(range(3), repeat=4):
        if next((a for a in b if a), 0) != 1:
            continue
        w = (-sum(b), *b, 0)
        if all(sum(a * x for a, x in zip(w, t)) % 3 for t in bad):
            yield [f.total(*(f.L(j + 1, c) for j, c in zip(rim, w)))]


def diamonds(P, head):
    # Transitive orientation of K4 without its long edge.
    for i, r in enumerate(P):
        for a, b in (r[2:], r[2:][::-1]):
            j, k = head[a], head[b]
            for c, d in (P[j][2:], P[j][2:][::-1]):
                l = head[d]
                if head[c] != k or len({i, j, k, l}) != 4:
                    continue
                for h, w in (P[k][2:], P[k][2:][::-1]):
                    if head[h] != l:
                        continue
                    S = frozenset((i, j, k, l))
                    rim, interior = boundary(P, S)
                    if len(rim) != 6:
                        continue
                    z = next(q for q in P[j][:2] if q != a)
                    yield S, (a, b, c, d, h), (*r[:2], z, w, *P[l][2:])


def diamond_solution(P, owner, head, e, g, value, base, choices, log):
    for S, inside, rim in diamonds(P, head):
        x, y, z, w, u, v = rim
        special = dict(zip(inside, (1, -1, -1, -1, 1)))
        delta = (special.get(e, 0) - special.get(g, 0)) % 3
        if delta:
            log.append(("internal",))
            d = delta * value
            return {j: ((special.get(j, 0) - special.get(g, 0)) * d) % 3 for j in owner}
        f1, f2 = (z, w) if e in inside else (e, g)
        A = base + [
            f.total(f.L(x + 1), f.L(y + 1), f.L(z + 1)),
            f.L(f2 + 1),
            f.plus(f.L(f1 + 1), f.L(0, -1)),
        ]
        L = [r for i, pair in enumerate(choices) if i not in S for r in pair]
        I, path = f.choose(A, L)
        if len(I) * 2 != len(L):
            continue
        sol = f.solution(A + [L[t] for t in I])
        if not sol:
            continue
        X = {j: f.value(f.L(j + 1), sol) for j in owner}
        r, s = X[z], X[w]
        X.update(zip(inside, (r, r, (-r - s) % 3, s, s)))
        d = (X[e] - X[g]) * value % 3
        assert d
        log.append(("diamond", len(S), len(path) - 1))
        return {j: (t - X[g]) * d % 3 for j, t in X.items()}


def halves(P, U, rim, e, g, value, log):
    # Both marks cross. The normalized boundary must be the very same
    # six readings from each side. This check can certify a negative.
    V = set(range(len(P))) - U
    A, B = table(P, U, rim), table(P, V, rim)
    i, j = rim.index(e), rim.index(g)
    keys = sorted(A.keys() & B.keys())
    live = [x for x in keys if x[i] != x[j]]
    log.append(("joined", len(A), len(B), len(keys), len(live)))
    if not live:
        return False
    x = live[0]
    d = (x[i] - x[j]) * value % 3
    return {t: (q - x[j]) * d % 3 for t, q in (A[x] | B[x]).items()}


def positive_search(P, e, g, value, log, limit=8):
    if e == g:
        return False
    owner = {j: i for i, R in enumerate(P) for j in R[2:]}
    head = {j: i for i, R in enumerate(P) for j in R[:2]}
    N = [set() for _ in P]
    for j, i in owner.items():
        k = head[j]
        if k in N[i] or i == k:
            return None
        N[i].add(k)
        N[k].add(i)
    base = []
    choices = []
    for R in P:
        x, y, z, t = (f.L(j + 1) for j in R)
        base.append(f.total(x, y, z[::-1], t[::-1]))
        choices.append([f.plus(x, y[::-1]), f.plus(z, t[::-1])])
    hit = diamond_solution(P, owner, head, e, g, value, base, choices, log)
    if hit:
        return hit
    base += [f.L(g + 1), f.plus(f.L(e + 1), f.L(0, -value))]
    split = None
    for U in patches(N, min(limit, len(P) - 2)):
        rim, both = boundary(P, U)
        if len(rim) != 6 or {e, g} & both:
            continue
        if {e, g} <= set(rim) and len(P) - len(U) <= limit and len(U) <= len(P) // 2:
            split = U, rim
        T = table(P, U, rim)
        sgn = [1 if owner[i] in U else -1 for i in rim]
        for extra in conditions(T, rim, sgn):
            A = base + extra
            if f.solution(A) is None:
                continue
            L = [r for i, pair in enumerate(choices) if i not in U for r in pair]
            I, path = f.choose(A, L)
            if 2 * len(I) != len(L):
                continue
            sol = f.solution(A + [L[t] for t in I])
            assert sol
            X = {j: f.value(f.L(j + 1), sol) for j in owner if j not in both}
            lift_table(T, rim, X)
            assert X[e] == value and X[g] == 0
            log.append(("patch", len(U), 3 * len(T), len(extra), len(path) - 1))
            return X
    if split is not None:
        return halves(P, *split, e, g, value, log)
    return None


def read(C, literal, log=None, limit=8, *, backend=positive_search):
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
                P, sc, e, g, v = H
                X = backend(P, e, g, v, log, limit)
                if X is None:
                    continue
                if X is False:
                    return False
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
