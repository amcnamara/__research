"""One interior colour request on the actual rejoined chart.
A local impossibility proves False. An unsuccessful line search declines.
"""

from collections import Counter
from itertools import combinations

import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_a_ternary_arc_when_two_negative_links_cancel import positive as centered
from reading_a_ternary_arc_without_a_common_centre import legal, positive
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions
from realizing_ternary_measurements_through_dense_offsets import (
    coefficients,
    construct,
    order,
    patterns,
)


def opposite(p):
    return p.translate(str.maketrans("FB", "BF"))


def active(k):
    if k == 3:
        yield "11", "BF"
        yield "11211", "BFFBF"
        return
    for w, p in patterns(k):
        yield w, p
        if len(w) > 2:
            yield w[::-1], opposite(p[::-1])


def motion(U, k, w):
    """c=0. Sums w at the start of U and zeros elsewhere."""
    z = [int(a) for a in w] + [0] * (len(U) - len(w))
    X = {}
    s = sum(z[1 : 1 + k])
    for j, (a, b) in enumerate(U):
        X[b] = (-s) % 3
        X[a] = (z[j] + s) % 3
        s += z[(j + k + 1) % len(U)] - z[(j + 1) % len(U)]
    return X


def move(L, i):
    return L[i:] + L[:i]


def candidates(U, k, g, h):
    """Requested cell is at ordered position zero."""
    a, b = U[0]
    c, d = U[-k][0], U[-k - 1][1]
    for w, p in active(k):
        X = motion(U, k, w)
        for i in range(len(U)):
            v, w0 = U[i]
            if not X[v] == X[w0] == X[U[i - k][0]] == X[U[i - k - 1][1]]:
                continue
            V = move(U, -i)
            D = motion(V, k, w)
            if (D[g] + D[h] + D[a]) % 3:
                assert D[b] == D[c] == D[d] == D[a]
                yield V, D, p


def try_pattern(U, k, d, pattern, changes=()):
    equations = []
    for i, (a, b) in enumerate(U):
        x, y = U[i - k][0], U[i - k - 1][1]
        u, v = (f.plus(f.L(e + 1), f.L(0, d[e])) for e in (x, y))
        r, s = f.L(a + 1), f.L(b + 1)
        equations.append(f.total(r, s, u[::-1], v[::-1]))
        equations.append(
            f.plus(r, s[::-1])
            if (pattern[i] == "F") != (i in changes)
            else f.plus(u, v[::-1])
        )
    sol = f.solution(equations)
    if sol:
        return {e: f.value(f.L(e + 1), sol) for a in U for e in a}


def repairs(L, R, k):
    yield ()
    # At each gap the k positions beside either block keep their lines.
    for m, n in (L, R):
        yield from ((x,) for x in range(m + k, n - k))
    for m, n in (L, R):
        for a, b in combinations(range(m + k, n - k), 2):
            if b - a <= k:
                yield a, b


def attach(V, k, d, p, D, log):
    n = len(V)
    c = coefficients(V, k, d)
    # A compact uncharged dual in the other part of the cycle.
    m = len(p)
    if n < m + 8 * k + 4 * k + 3:
        return
    for w, t in patterns(k):
        for s in range(m + 4 * k, n - 4 * k - len(w) + 1):
            if sum(int(x) * c[s + i] for i, x in enumerate(w)) % 3:
                continue
            pattern = opposite(p) + "F" * (s - m) + t + "B" * (n - s - len(w))
            for changes in repairs((m, s), (s + len(w), n), k):
                X = try_pattern(V, k, d, pattern, changes)
                if X:
                    log.append(("block", p, w, s, changes))
                    return [{e: (X[e] + a * D[e]) % 3 for e in X} for a in range(3)]
            if k > 2:
                return


def contours(P, d, row, g, h, log):
    chart = order(P)
    if not chart:
        return
    step, U = chart
    n = len(P)
    k = step - 1
    i = next(i for i, a in enumerate(U) if row[2] in a)
    U = move(U, i)
    if not {g, h} <= set(row):
        for V, D, p in candidates(U, k, g, h):
            line = attach(V, k, d, p, D, log)
            if line:
                yield from line
                return
            if k > 2:
                break
    # Pulses at 0 and -1 give the two opposite local motions.
    if n >= 12 * k + 5:
        for j in (0, -1):
            V = move(U, j)
            X = construct(V, k, d, Counter(V[0]), 0, log)
            D = motion(V, k, "11")
            yield from ({e: (x + a * D[e]) % 3 for e, x in X.items()} for a in range(3))


def charts(E, cells, mark):
    # Reuse both readers with an arbitrary exterior colour as a probe.
    e = cells[mark][1][2]
    tags = list(E[e][2].values())
    for rows, P, form, d, _, g, h, S, _ in positive(E, cells, tags[0]):
        yield rows, P, form, d, g, h, S, 0
    for tag in tags:
        for rows, z, key in centered(E, cells, tag):
            if key is not None:
                P, factor, _, g, h, _ = key
                form = {
                    e: (a, -a * f.value(f.L(e + 1), z) % 3) for e, a in factor.items()
                }
                origin = f.value(rows[mark][0], z)
                yield rows, P, form, {e: 0 for e in form}, g, h, 0, origin


def allowed(E, cell, terms, row, form, d, g, h, S, origin):
    """All local labels after enforcing any local occurrence of both anchors."""
    inside, ports, frames = cell
    u = ports[2]
    gauge = f.value(f.L(u + 1), terms[2]) * form[u][0] % 3
    out = [set() for _ in inside]
    for key, old in f.STATES.items():
        X = {
            e: ((x - o - origin) * gauge - (d[e] if j < 2 else 0)) % 3
            for j, (x, o, e) in enumerate(zip(key, (0, 1, 0, 2), row))
        }
        if g in X and h in X and (X[g] + X[h] + S) % 3:
            continue
        for j, e in enumerate(inside):
            x = frames[2 + j // 2].index(old[j])
            out[j].add(E[e][2][x, f.perm(E, e)[x]])
    return out


def choices(E, cells, i, log):
    for rows, P, form, d, g, h, S, origin in charts(E, cells, i):
        if len(set(P[i])) < 4:
            continue
        opts = allowed(E, cells[i], rows[i], P[i], form, d, g, h, S, origin)
        candidates = set.union(*opts)
        log.append(("local", len(P), tuple(map(len, opts))))
        seen = set()
        for X in contours(P, d, P[i], g, h, log):
            assert legal(P, d, X)
            z = (S + X[g] + X[h]) % 3
            sol = f.total(
                f.L(0), *(f.L(e + 1, a * (X[e] + z - b)) for e, (a, b) in form.items())
            )
            J = f.lift(E, cells, rows, sol)
            assert all(len(Z & J) == 1 for Z in opts)
            yield candidates, J
            seen.update(J & candidates)
            if seen == candidates:
                return
        yield candidates, None


def read(C, literal, log=None):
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
    tag = rare.get(literal)
    graph = f.identify(M.triples, parallel=True)
    if tag is None or not graph:
        return
    sides, E = graph
    for part in partitions(sides, E):
        count, cells = frames(E, part)
        if not count:
            continue
        for i, (inside, _, _) in enumerate(cells):
            if not any(tag in E[e][2].values() for e in inside):
                continue
            for possible, J in choices(E, cells, i, log):
                if tag not in possible:
                    return False
                if J and tag in J:
                    W = M.old_word(J, pay=False)
                    assert W[abs(literal)] == int(literal > 0)
                    assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
                    return W
