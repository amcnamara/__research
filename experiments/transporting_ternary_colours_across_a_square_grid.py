"""A signed slope test followed by a sufficient extension on interacting circuits.

All indices refer to recovered occurrences. Only an inconsistent linear sum
can return False. No circuit policy is used as an emptiness certificate.
"""

from collections import defaultdict
from itertools import combinations, product

from choosing_one_signed_cover_by_two_matching_parities import identify
from implication_pair_selection import solve_binary
from rainbow_matchings_in_the_compact_sat_source import RainbowSource


def slope(sides, E, request):
    # Row combinations killing every free column in the ternary sum system.
    adj = [[] for _ in sides]
    residual = [0 for _ in sides]
    for u, v, p in E:
        hit = [xy for xy in p if p[xy] == request]
        if hit:
            x, y = hit[0]
            residual[u] -= x
            residual[v] += y
            continue
        P = dict(p.keys())
        sign = (P[1] - P[0]) % 3
        residual[v] += P[0]
        adj[u].append((v, sign))
        adj[v].append((u, sign))

    weights = {}
    dimension = len(E) - int(request is not None) - len(sides)
    for u in range(len(sides)):
        if u in weights:
            continue
        Q = [u]
        weights[u] = 1
        ok = True
        for v in Q:
            for w, sign in adj[v]:
                c = weights[v] * sign % 3
                if w in weights:
                    ok &= weights[w] == c
                else:
                    weights[w] = c
                    Q.append(w)
        if ok:
            dimension += 1
            if sum(weights[v] * residual[v] for v in Q) % 3:
                return False
    return dimension


def geometry(sides, E):
    # Each vertex lies on just one square. Every unused edge is an arc.
    edge = {}
    N = [set() for _ in sides]
    for e, (u, v, _) in enumerate(E):
        N[u].add(v)
        N[v].add(u)
        edge[u, v] = e
    box = {}
    for u, side in enumerate(sides):
        if side:
            continue
        for a, b in combinations(sorted(N[u]), 2):
            for v in sorted(N[a] & N[b]):
                if v > u:
                    if any(t in box for t in (u, v, a, b)):
                        return
                    for t in (u, v, a, b):
                        box[t] = u
    if len(box) != len(sides):
        return

    tail, head = defaultdict(dict), defaultdict(dict)
    arcs = []
    for e, (u, v, _) in enumerate(E):
        a, b = box[u], box[v]
        if a != b:
            tail[a][b] = head[b][a] = e
            arcs.append(e)
    boxes = sorted(set(box.values()))
    if any(len(tail[u]) != 2 or len(head[u]) != 2 for u in boxes):
        return

    # Two length-two walks to a common vertex mean a turn in the grid.
    link = defaultdict(list)

    def join(a, b, flip):
        link[a].append((b, flip))
        link[b].append((a, flip))

    for u in boxes:
        join(*tail[u].values(), 1)
        join(*head[u].values(), 1)
        for a, e in head[u].items():
            for b, f in tail[u].items():
                join(e, f, int(len(tail[a].keys() & head[b].keys()) > 1))

    axes = {}
    for e in arcs:
        if e in axes:
            continue
        Q = [e]
        axes[e] = 0
        for j in Q:
            for k, flip in link[j]:
                val = axes[j] ^ flip
                if k in axes:
                    if val != axes[k]:
                        return
                else:
                    axes[k] = val
                    Q.append(k)

    for first in range(2):

        def order(S, first=first):
            return sorted(S.values(), key=lambda e: axes[e] ^ first)

        cells = []
        for u in boxes:
            incoming, outgoing = order(head[u]), order(tail[u])
            inside = [edge[E[a][0], E[b][1]] for a in outgoing for b in incoming]
            cells.append((incoming, outgoing, inside))
        yield cells


def local(E, incoming, outgoing, inside):
    # Given the four internal edges, any missing colour is determined.
    R = {}
    for opts in product(*(E[e][2] for e in inside)):
        a, b, c, d = opts
        pairs = [(a[1], c[1]), (b[1], d[1]), (a[0], b[0]), (c[0], d[0])]
        if any(x == y for x, y in pairs):
            continue
        x, y, z, t = (3 - i - j for i, j in pairs)
        if (t, y) not in E[inside[-1]][2]:
            continue
        J = {E[e][2][xy] for e, xy in zip(inside, opts)}
        for e, reading in zip(outgoing, (z, t)):
            p = E[e][2]
            J.add(p[reading, dict(p.keys())[reading]])
        R[x, y] = (z, t), J
    if len(R) != 6 or any(
        len({xy[i] for xy in R if xy[1 - i] == c}) != 2
        for i in range(2)
        for c in range(3)
    ):
        return None
    moves = []
    for i in (0, 1):
        e = outgoing[i]
        pairs = {(xy[i], dict(E[e][2].keys())[z[i]]) for xy, (z, _) in R.items()}
        if len(pairs) != 3 or len(dict(pairs)) != 3 or len({b for _, b in pairs}) != 3:
            return None
        moves.append(dict(pairs))
    return moves, R


def choose(domains, tables, log):
    # Find two phase anchors covering all ternary domains, then 2-SAT.
    n = len(domains)
    nbr = [{i} for i in range(n)]
    for i, j, _ in tables:
        nbr[i].add(j)
        nbr[j].add(i)
    full = {i for i in range(n) if len(domains[i]) > 2}
    A = next(
        (
            a
            for t in range(3)
            for a in combinations(range(n), t)
            if full <= set().union(*(nbr[i] for i in a))
        ),
        None,
    )
    if A is None:
        return None
    log.append(("lines", n, len(A), sum(len(D) == 3 for D in domains)))
    for guess in product(*(domains[i] for i in A)):
        D = [set(vals) for vals in domains]
        for i, value in zip(A, guess):
            D[i] = {value}
        for i, j, R in tables:
            if len(D[i]) == 1 or len(D[j]) == 1:
                good = [(x, y) for x, y in R if x in D[i] and y in D[j]]
                D[i] = {x for x, y in good}
                D[j] = {y for x, y in good}
        if not all(1 <= len(d) <= 2 for d in D):
            continue
        values = [sorted(d) * (3 - len(d)) for d in D]
        clauses = [
            ((1 - 2 * a) * (i + 1), (1 - 2 * b) * (j + 1))
            for i, j, R in tables
            for a, b in product(range(2), repeat=2)
            if (values[i][a], values[j][b]) not in R
        ]
        hits = solve_binary(n, clauses)
        if hits is not None:
            log.append(("binary", len(clauses), sum(len(d) == 2 for d in D)))
            return [v[int(i + 1 in hits)] for i, v in enumerate(values)]
    return None


def trace(E, cells, request, log):
    succ, move, rows = {}, {}, []
    for incoming, outgoing, inside in cells:
        data = local(E, incoming, outgoing, inside)
        if data is None:
            return None
        motions, R = data
        for e, j, p in zip(incoming, outgoing, motions):
            succ[e] = j
            move[e] = p
        if request is not None and any(
            request in E[e][2].values() for e in inside + outgoing
        ):
            R = {k: v for k, v in R.items() if request in v[1]}
        rows.append((incoming, R))

    line, phase, domains = {}, {}, []
    for e in succ:
        if e in line:
            continue
        j, p = e, list(range(3))
        while j not in line:
            line[j] = len(domains)
            phase[j] = p
            p = [move[j][z] for z in p]
            j = succ[j]
        assert j == e
        domains.append([x for x in range(3) if x == p[x]])

    tables = []
    for (e, f), R in rows:
        anchors = {
            (a, b): R[phase[e][a], phase[f][b]][1]
            for a, b in product(range(3), repeat=2)
            if (phase[e][a], phase[f][b]) in R
        }
        tables.append((line[e], line[f], anchors))
    choices = choose(domains, tables, log)
    if choices is not None:
        return set().union(*(R[choices[i], choices[j]] for i, j, R in tables))


def search(T, request, log):
    graph = identify(T)
    if graph is None:
        return None
    sides, E = graph
    d = slope(sides, E, request)
    log.append(("slope", d))
    if d is False:
        return False
    for cells in geometry(sides, E):
        J = trace(E, cells, request, log)
        if J is not None:
            assert len(J) == len(E) and (request is None or request in J)
            return J
    return None


def read(C, literal=None, log=None):
    try:
        M = RainbowSource(C)
    except ValueError:
        return None
    rare = {}
    for i, (core, (bit, mask)) in enumerate(zip(M.source.cores, M.local)):
        j = bit.bit_length() - 1
        rare[core.sites[j] * (-1 if mask & bit else 1)] = i
    if literal is not None and literal not in rare:
        return None
    J = search(M.triples, rare.get(literal), log if log is not None else [])
    if not J:
        return J
    W = M.old_word(J, pay=False)
    assert literal is None or W[abs(literal)] == int(literal > 0)
    assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
    return W
