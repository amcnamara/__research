"""Find one cover on transported cubic colours, without a basis of all covers.

A request is a signed rare literal. A word is checked against every input
clause. False is an empty branch and None is a refusal, including when two
inconsistent components might cancel. The assumed input format is printed_rows
up to name and sign changes and ordering, as in RainbowSource.
"""

from itertools import combinations, product
from collections import defaultdict
from functools import reduce
from operator import xor

import networkx as nx

from matching_two_parities_after_fixing_a_boundary_edge import bipartite_cpm
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets


def identify(T, *, parallel=False):
    names = {}
    parts = defaultdict(list)
    for s in (0, 1):
        for a, J in buckets(T, range(len(T)), s).items():
            name = s, tuple(sorted(T[i][2] for i in J))
            if len(set(name[1])) != 3:
                return None
            names[s, a] = name
            parts[name].append(a)
    if any(len(S) != 3 for S in parts.values()):
        return None
    labels = sorted(parts)
    lhs = [v[0] for v in labels]
    U = [sorted(parts[v]) for v in labels]
    idx = {v: i for i, v in enumerate(labels)}
    edges = []
    J = buckets(T, range(len(T)), 2)
    for e in range(len(J)):
        ends = {tuple(idx[names[s, T[i][s]]] for s in (0, 1)) for i in J[e]}
        if len(ends) != 1 or any(len({T[i][s] for i in J[e]}) != 3 for s in (0, 1)):
            return None
        ((a, b),) = ends
        options = {}
        for i in J[e]:
            x, y, _ = T[i]
            options[U[a].index(x), U[b].index(y)] = i
        edges.append((a, b, options))
    G = nx.Graph((a, b) for a, b, _ in edges)
    if (not parallel and len(G.edges) != len(edges)) or not nx.is_connected(G):
        return None
    return lhs, edges


def charts(sides, E, omit):
    adj = defaultdict(list)
    for e, (a, b, p) in enumerate(E):
        if e not in omit:
            adj[a].append((b, dict(p.keys())))
            adj[b].append((a, {y: x for x, y in p}))
    blocks = []
    seen = set()
    for v in range(len(sides)):
        if v in seen:
            continue
        opts = []
        for x in range(3):
            d = {v: x}
            Q = [v]
            for u in Q:
                for w, s in adj[u]:
                    y = s[d[u]]
                    if w not in d:
                        d[w] = y
                        Q.append(w)
                    elif d[w] != y:
                        break
                else:
                    continue
                break
            else:
                opts.append(d)
        if not opts:
            return
        blocks.append(opts)
        seen.update(opts[0])
    for t in product(*blocks):
        yield {v: x for d in t for v, x in d.items()}


def attempt(sides, E, D, fixed, log, audit=False):
    # A nonzero endpoint bit is 0 or 1 in a frame with distinguished colour D.
    regular = {}

    used = [[] for _ in sides]
    required = set()
    for e, (a, b, tab) in enumerate(E):
        if e in fixed:
            x, y = fixed[e]
            for v, t in [(a, x), (b, y)]:
                if t in used[v]:
                    return False
                used[v].append(t)
                if t == D[v]:
                    required.add(v)
            continue
        if (D[a], D[b]) not in tab:
            raise ValueError("uncovered mismatch")
        x, y = next((x, y) for x, y in tab if x != D[a])
        regular[e] = int((x - D[a]) % 3 != (y - D[b]) % 3)
    if sum(1 - 2 * sides[v] for v in required):
        return False
    # At a vertex the two off-line incidences get opposite bits. Cut
    # open the fixed incidences, recording their bit on the cut end.
    charge = reduce(xor, regular.values(), 0)
    for u, C in enumerate(used):
        for c in C:
            if c != D[u]:
                charge ^= ((c - D[u]) % 3) - 1
    if audit:
        # With one open path, a fixed full matching parity ensures that
        # no cycle component can change the sign of the completion.
        T = bipartite_cpm(len(sides), [(*E[e][:2], regular[e]) for e in regular], sides)
        log.append(("full", sorted(T)))
    names = [v for v in range(len(sides)) if v not in required]
    idx = {v: i for i, v in enumerate(names)}
    ids = [e for e in regular if all(v in idx for v in E[e][:2])]
    M = [(idx[E[e][0]], idx[E[e][1]], regular[e]) for e in ids]
    table = bipartite_cpm(len(names), M, [sides[v] for v in names])
    log.append((len(names), charge, sorted(table)))
    if charge not in table:
        return False
    J = {ids[i] for i in table[charge]}
    out = {E[e][2][xy] for e, xy in fixed.items()}
    for e in J:
        a, b, p = E[e]
        out.add(p[D[a], D[b]])
        used[a].append(D[a])
        used[b].append(D[b])

    # Traverse open paths before the remaining circuits.
    def put(e, u, c):
        a, b, p = E[e]
        x, y = next(xy for xy in p if xy[int(u == b)] == c)
        return p[x, y], (b, y) if u == a else (a, x)

    nxt = defaultdict(set)
    for e in regular.keys() - J:
        a, b, _ = E[e]
        nxt[a].add(e)
        nxt[b].add(e)
    cycles = []
    for u in sorted(nxt, key=lambda w: len(nxt[w])):
        while nxt[u]:
            v = u
            c = next(x for x in range(3) if x != D[v] and x not in used[v])
            size = 0
            while nxt[v]:
                e = min(nxt[v])
                f, (w, y) = put(e, v, c)
                nxt[v].remove(e)
                nxt[w].remove(e)
                out.add(f)
                used[v].append(c)
                if y in used[w]:
                    log.append("incompatible")
                    return None
                used[w].append(y)
                v = w
                c = 3 - y - D[w]
                size += 1
            cycles.append(size)
    log.append(("word", sorted(cycles)))
    assert len(out) == len(E) and all(len(set(X)) == len(X) == 3 for X in used)
    return out


def search(T, request, log, limit=2, audit=False):
    answer = identify(T)
    if answer is None:
        return None
    sides, E = answer
    pinned = () if request is None else (T[request][2],)
    if pinned:
        anchor = next(xy for xy, i in E[pinned[0]][2].items() if i == request)
    for k in range(limit + 1 - len(pinned)):
        for cuts in combinations([e for e in range(len(E)) if e not in pinned], k):
            omit = pinned + cuts
            for D in charts(sides, E, omit):
                log.append(("chart", omit))
                open_branch = False
                for data in product(*(E[e][2] for e in cuts)):
                    F = dict(zip(cuts, data))
                    if pinned:
                        F[pinned[0]] = anchor
                    r = attempt(sides, E, D, F, log, audit)
                    if r is None:
                        open_branch = True
                    elif r:
                        return r
                if not open_branch:
                    return False
    return None


def read(C, literal=None, log=None, *, limit=2, audit=False):
    if log is None:
        log = []
    try:
        model = RainbowSource(C)
    except ValueError:
        return None
    rare = {}
    for i, (core, (bit, mask)) in enumerate(zip(model.source.cores, model.local)):
        j = bit.bit_length() - 1
        rare[core.sites[j] * (-1 if mask & bit else 1)] = i
    if literal is not None and literal not in rare:
        return None
    J = search(model.triples, rare.get(literal), log, limit, audit)
    if not J:
        return J
    W = model.old_word(J, pay=False)
    if literal is not None:
        assert W[abs(literal)] == int(literal > 0)
    assert all(any(W[abs(x)] == int(x > 0) for x in row) for row in C)
    return W
