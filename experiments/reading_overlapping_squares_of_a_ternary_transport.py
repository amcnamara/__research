"""Recover square partitions without selecting a grid orientation.
The complete() step is from 87a64d5e5. None always means undecided.
"""
from collections import defaultdict, deque
from itertools import combinations, product

from finding_a_cover_by_one_ternary_equation_per_square import (
    RainbowSource, complete, identify, normalize, perm, slope
)


def partitions(sides, E):
    """All vertex partitions on a connected cubic bipartite input."""
    N = [set() for _ in sides]
    for u, v, _ in E:
        N[u].add(v)
        N[v].add(u)

    def opposite(u, a, b):
        C = N[a] & N[b]
        if len(C) != 2:
            return
        v, = C - {u}
        left, right = sorted((u, v)), sorted((a, b))
        return tuple(right + left if sides[u] else left + right)

    for a, b in combinations(sorted(N[0]), 2):
        pending = deque([0])
        seen = set()
        cells = []
        while pending:
            u = pending.popleft()
            if u in seen:
                continue
            pair = [a, b] if not cells else sorted(N[u] - seen)
            if len(pair) != 2:
                break
            t = opposite(u, *pair)
            if t is None or seen.intersection(t):
                break
            cells.append(t)
            seen.update(t)
            for v in t:
                pending.extend(sorted(N[v] - seen))
        if len(seen) == len(N):
            yield cells


def frames(E, cells):
    """Return exact count of admissible occurrence choices and one chart."""
    adj = defaultdict(set)
    occ = defaultdict(list)
    for i, (u, v, _) in enumerate(E):
        adj[u].add(i)
        adj[v].add(i)
        occ[u, v].append(i)
    data, count = [], 1
    for u, v, a, b in cells:
        ok = []
        for e in product(occ[u, a], occ[u, b], occ[v, a], occ[v, b]):
            h = normalize(E, e)
            if h is not None:
                ports = tuple(next(iter(adj[x] - set(e))) for x in (a, b, u, v))
                ok.append((e, ports, h))
        if not ok:
            return 0, None
        count *= len(ok)
        data.append(ok[0])
    return count, data


def strip_order(E, cells):
    owner = {v: j for j, t in enumerate(cells) for v in t}
    adj = [defaultdict(int) for _ in cells]
    for u, v, _ in E:
        i, j = owner[u], owner[v]
        if i != j:
            adj[i][j] += 1
            adj[j][i] += 1
    if any(len(L) > 2 for L in adj):
        return
    u = min(range(len(adj)), key=lambda i: len(adj[i]))
    # Leave a lightest link for closing the cycle. A heavy closing
    # link in a 3,1,3,1 ring can give a six-edge prefix cut.
    closing = None
    if len(adj[u]) == 2:
        _, u, closing = min((d,i,j) for i,L in enumerate(adj) for j,d in L.items())
    seen, seq = set(), []
    while u not in seen:
        seen.add(u)
        seq.append(u)
        more = set(adj[u]) - seen
        if len(seq) == 1:
            more.discard(closing)
        if not more:
            break
        u = min(more)
    if len(seq) == len(adj):
        return seq


def exact(E, cells, order, request):
    """Count by edge occurrence in the old source. Keep one trace per state."""
    adj = defaultdict(set)
    for e, (u, v, _) in enumerate(E):
        adj[u].add(e)
        adj[v].add(e)
    opposite = [perm(E, e) for e in range(len(E))]
    J = [{x: i for (x, y), i in p.items()} for _, _, p in E]
    pin = {e: x for e, D in enumerate(J) for x, i in D.items() if i == request}
    table = {(): (1, None)}
    peak = 1
    live = set()
    for k in order:
        u, v, a, b = cells[k]
        inside = [min(adj[x] & adj[y]) for x in (u, v) for y in (a, b)]
        ports = [next(iter(adj[x] - set(inside))) for x in cells[k]]
        outside = {e for e in ports if ports.count(e) == 1}
        head = sorted(live & outside)
        live ^= outside
        assert len(live) <= 4
        out = defaultdict(list)
        for z in product(range(3), repeat=4):
            X = dict(zip(inside, z))
            for x, e in zip(cells[k], ports):
                left = x in (u, v)
                values = {X[g] if left else opposite[g][X[g]]
                          for g in adj[x] & set(inside)}
                if len(values) < 2:
                    break
                h = 3 - sum(values)
                t = h if left else opposite[e].index(h)
                if X.setdefault(e, t) != t:
                    break
            else:
                if any(t != pin.get(e, t) for e, t in X.items()):
                    continue
                key = tuple(X[e] for e in head)
                remember = tuple(J[e][t] for e, t in X.items() if e not in head)
                out[key].append((X, remember))
        fresh = {}
        for prev, (mass, path) in table.items():
            D = dict(prev)
            for X, remember in out[tuple(D[e] for e in head)]:
                sig = tuple((e, X[e] if e in X else D[e]) for e in sorted(live))
                n, trace = fresh.get(sig, (0, (remember, path)))
                fresh[sig] = (n + mass, trace)
        table = fresh
        peak = max(peak, len(table))
    if not table:
        return 0, False, peak
    mass, trace = table[()]
    cover = set()
    while trace:
        row, trace = trace
        cover.update(row)
    assert len(cover) == len(E) and (request is None or request in cover)
    return mass, cover, peak


def search(T, request=None, log=None):
    if log is None:
        log = []
    raw = identify(T, parallel=True)
    if raw is None:
        return None
    sides, E = raw
    P = list(partitions(sides, E))
    charts = [frames(E, cells) for cells in P]
    log.append(("geometric", len(P), tuple(n for n, _ in charts)))
    if not P:
        return None
    order = strip_order(E, P[0])
    if order is not None:
        count, J, peak = exact(E, P[0], order, request)
        log.append(("count", count, peak))
        return J
    assert len(P) == 1
    n, data = charts[0]
    if not n:
        return None
    d = slope(sides, E, request)
    log.append(("slope", d))
    if d is False:
        return False
    return complete(E, data, request, log)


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
    J = search(M.triples, rare.get(literal), log)
    if not J:
        return J
    W = M.old_word(J, pay=False)
    assert literal is None or W[abs(literal)] == int(literal > 0)
    assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
    return W
