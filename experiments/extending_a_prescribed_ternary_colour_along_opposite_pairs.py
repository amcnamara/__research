"""Follow signed nonzero deviations in a common centred square chart."""

from itertools import product

import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions

ALLOWED = [
    (a, b, c, d)
    for a, b, c, d in product(range(3), repeat=4)
    if (a + b - c - d) % 3 == 0 and (a == b or c == d)
]
MEMORY = {
    (i, j): sorted(
        [z for z in ALLOWED if z[i] == j], key=lambda z: sum(bool(a) for a in z)
    )
    for i, j in product(range(4), range(1, 3))
}


def follow(signs, neighbor, seeds, cap, required):
    # No fresh nonzero components are needed away from the requested site.
    stack = [(seeds, {}, 0)]
    visits = 0
    while stack:
        Q, marked, k = stack.pop()
        visits += 1
        while Q:
            v, i, z = Q.pop()
            if v in marked:
                if marked[v][i] != z:
                    break
                continue
            for vals in reversed(MEMORY[i, z]):
                if v in required and vals != required[v]:
                    continue
                cost = k + int(sum(bool(t) for t in vals) >= 3)
                if cost > cap:
                    continue
                todo = Q.copy()
                for a, t in enumerate(vals):
                    u, b = neighbor[v, a]
                    y = t * signs[v, a] % 3
                    if u in marked:
                        if marked[u][b] != y:
                            break
                    elif t:
                        todo.append((u, b, y))
                else:
                    stack.append((todo, marked | {v: vals}, cost))
            break
        else:
            return marked, k, visits
    return None, cap, visits


def deviation(E, D, request, log, budget=2):
    rows = list(f.port_rows(E, D))
    C, L = f.equations(rows)
    center = f.solution(C + L)
    if center is None:
        return None
    J = f.lift(E, D, rows, center)
    if request in J or request is None:
        log.append(("center",))
        return J
    endpoints = {}
    signs = {}
    values = []
    for v, (inside, P, h) in enumerate(D):
        values.append([f.value(r, center) for r in rows[v]])
        for i, e in enumerate(P):
            endpoints[v, i] = e
            signs[v, i] = f.value(rows[v][i], f.L(e + 1))
    pair = {}
    memory = {}
    for vi, e in endpoints.items():
        if e in memory:
            other = memory[e]
            pair[vi], pair[other] = other, vi
        else:
            memory[e] = vi
    change = {t: signs[t] * signs[q] % 3 for t, q in pair.items()}
    for cap in range(budget + 1):
        for seed, required in roots(E, D, values, request):
            marks, k, visits = follow(change, pair, [seed], cap, required)
            log.append(("probe", cap, visits))
            if marks is None:
                continue
            arcs = {
                endpoints[u, i]: r[i] * signs[u, i] % 3
                for u, r in marks.items()
                for i in (2, 3)
            }
            answer = f.plus(center, f.total(*(f.L(e + 1, x) for e, x in arcs.items())))
            J = f.lift(E, D, rows, answer)
            assert request in J
            log.append(("word", k, len(marks), sum(bool(x) for x in arcs.values())))
            return J
    return None


def roots(E, D, values, request):
    for v, (inside, P, h) in enumerate(D):
        for i in (2, 3):
            for (x, _), j in E[P[i]][2].items():
                if j == request:
                    yield (v, i, (h[i][x] - values[v][i]) % 3), {}
                    return
        for p, e in enumerate(inside):
            for (x, _), j in E[e][2].items():
                if j != request:
                    continue
                for state, inside_colours in f.STATES.items():
                    if inside_colours[p] != h[2 + p // 2][x]:
                        continue
                    vals = tuple((a - b) % 3 for a, b in zip(state, values[v]))
                    assert vals in ALLOWED and any(vals)
                    i = next(i for i, w in enumerate(vals) if w)
                    yield (v, i, vals[i]), {v: vals}
                return


def read(C, literal=None, log=None, budget=2):
    """Return a checked word or None on decline, including exhausted budget."""
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return None
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    if literal is not None and literal not in rare:
        return None
    graph = f.identify(M.triples, parallel=True)
    if graph is None:
        return None
    sides, E = graph
    for cells in partitions(sides, E):
        count, D = frames(E, cells)
        if not count:
            continue
        J = deviation(E, D, rare.get(literal), log if log is not None else [], budget)
        if J:
            W = M.old_word(J, pay=False)
            assert literal is None or W[abs(literal)] == int(literal > 0)
            assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
            return W
    return None
