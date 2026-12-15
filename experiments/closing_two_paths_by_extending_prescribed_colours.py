"""Select one true triple after fixing at most three exceptional transports.

The optional callback handles only a cubic bipartite multigraph with three
artificial occurrences prescribed in three different colours. An answer of
False means infeasible, None means no decision. With a fixed exception cap
we return a word whenever one chart closes, even in the two-path case.
"""

from itertools import combinations, permutations, product
from collections import defaultdict
from matching_two_parities_after_fixing_a_boundary_edge import base
from choosing_one_signed_cover_by_two_matching_parities import identify
from rainbow_matchings_in_the_compact_sat_source import RainbowSource


def frames(n, E, omit):
    """Propagate the entire three-element frame on each remaining component."""
    adj = [[] for _ in range(n)]
    for e, (a, b, p) in enumerate(E):
        if e not in omit:
            # Pull a global name at u back to each local label at a.
            adj[a].append((b, {y: x for x, y in p}))
            adj[b].append((a, dict(p.keys())))
    maps = {}
    parts = []
    for v in range(n):
        if v in maps:
            continue
        maps[v] = (0, 1, 2)
        Q = [v]
        for u in Q:
            for a, p in adj[u]:
                r = tuple(maps[u][p[i]] for i in range(3))
                if a in maps:
                    if maps[a] != r:
                        return
                else:
                    maps[a] = r
                    Q.append(a)
        parts.append(Q)
    for perm in product(permutations(range(3)), repeat=len(parts) - 1):
        on = [None] * n
        for Q, r in zip(parts, ((0, 1, 2),) + perm):
            for u in Q:
                on[u] = tuple(r[x] for x in maps[u])
        yield on


def paint(n, E, forced, key):
    """Choose one colour class, then alternate on every remaining circle."""
    end = {v for e, c in forced.items() if c == key for v in E[e]}
    selected = {i for i, c in forced.items() if c == key}
    if len(end) != 2 * len(selected):
        return False
    rem = {v: i for i, v in enumerate(v for v in range(n) if v not in end)}
    ids = [i for i, (a, b) in enumerate(E) if i not in forced and a in rem and b in rem]
    J = base(len(rem), [(rem[E[i][0]], rem[E[i][1]], 0) for i in ids])
    if J is None:
        return False
    selected.update(ids[i] for i in J)
    out = {i: key for i in selected}
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(E):
        if i not in selected:
            adj[a].append(i)
            adj[b].append(i)
    assert all(len(q) == 2 for q in adj)
    flip = 3 - key
    for i in list(forced) + list(range(len(E))):
        if i in out:
            continue
        out[i] = forced.get(i, 0 if key else 1)
        Q = [i]
        for j in Q:
            for v in E[j]:
                a, b = adj[v]
                k = a ^ b ^ j
                if k not in out:
                    Q.append(k)
                    out[k] = flip - out[j]
                assert out[k] == flip - out[j]
    if any(out[i] != c for i, c in forced.items()):
        return None
    return out


def finish(n, E, F, frame, log, backend):
    half = defaultdict(list)
    for i, xy in F.items():
        for s, (v, c) in enumerate(zip(E[i][:2], xy)):
            t = frame[v][c]
            if v in half[t, s]:
                return False
            half[t, s].append(v)
    if any(len(half[c, 0]) != len(half[c, 1]) for c in range(3)):
        return False
    live = [i for i in range(len(E)) if i not in F]
    edges = [E[i][:2] for i in live]
    forced = {}
    for c in range(3):
        for uv in zip(half[c, 0], half[c, 1]):
            forced[len(edges)] = c
            edges.append(uv)
    order = sorted(range(3), key=lambda c: -len(half[c, 0]))
    sizes = tuple(len(half[c, 0]) for c in order)
    for c in order:
        X = paint(n, edges, forced, c)
        if X is not None:
            break
    if X is None:
        assert sizes == (1, 1, 1)
        if backend is not None:
            # Stable occurrence indices, forced colours 0,1,2 in order.
            X = backend(edges, tuple(sorted(forced, key=forced.get)))
    log.append((sizes, "outside" if X is None else "empty" if X is False else "word"))
    if X is None or X is False:
        return X
    assert all(X[e] == c for e, c in forced.items())
    seen = [set() for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        seen[u].add(X[i])
        seen[v].add(X[i])
    assert all(t == {0, 1, 2} for t in seen)
    J = {E[e][2][xy] for e, xy in F.items()}
    for j, i in enumerate(live):
        a, b, p = E[i]
        J.add(p[frame[a].index(X[j]), frame[b].index(X[j])])
    return J


def search(T, request, log, backend=None):
    graph = identify(T, parallel=True)
    if graph is None:
        return None
    sides, E = graph
    n = len(sides)
    goal = T[request][2]
    xy = next(z for z, i in E[goal][2].items() if i == request)
    for k in range(3):
        for exc in combinations([i for i in range(len(E)) if i != goal], k):
            omit = {goal, *exc}
            for frame in frames(n, E, omit):
                log.append(("chart", goal, exc))
                missing = False
                for data in product(*(E[i][2] for i in exc)):
                    F = dict(zip(exc, data))
                    F[goal] = xy
                    J = finish(n, E, F, frame, log, backend)
                    if J is None:
                        missing = True
                    elif J:
                        return J
                if not missing:
                    return False
    return None


def read(C, literal, log=None, backend=None):
    try:
        M = RainbowSource(C)
    except ValueError:
        return None
    rare = {}
    for i, (core, (bit, mask)) in enumerate(zip(M.source.cores, M.local)):
        j = bit.bit_length() - 1
        rare[core.sites[j] * (-1 if mask & bit else 1)] = i
    if literal not in rare:
        return None
    J = search(M.triples, rare[literal], log if log is not None else [], backend)
    if not J:
        return J
    W = M.old_word(J, pay=False)
    assert W[abs(literal)] == int(literal > 0)
    assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
    return W
