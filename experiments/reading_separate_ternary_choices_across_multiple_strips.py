"""Factor a matching at determined horizontal states of the two-row strips.

No field order, guard placement, or particular local transition is supplied.
After removing fixed readings, segments with at most two neighbours give an
ordinary path or cycle of small tables. A chart failure is never an exclusion.
"""

from collections import defaultdict
from functools import cache
from itertools import pairwise, product

from joining_ternary_strips_across_unpinned_links import strips
from retaining_a_matching_of_requested_ternary_colours import close, pairs, step, trits
from retaining_a_matching_of_requested_ternary_colours import read as recover


@cache
def reset(rows):
    live = {(x, x) for x in pairs}
    for row in rows:
        T = step(*row)
        live = {(x, z) for x, y in live for z, _ in T[y]}
    return live


def segments(v, U, k, d, given, cap):
    n = len(U)
    L = len(v)

    def ends(i):
        return U[i - k][0], U[(i + k) % n][0]

    def row(i, X):
        a, b = ends(i)
        return d[U[i - k - 1][1]], d[U[i - 1][1]], d[U[i][0]], (X[a] + d[a]) % 3, X[b]

    known = [row(i, given) if all(x in given for x in ends(i)) else None for i in v]
    cuts = {}
    for j in range(L):
        chunk = tuple(known[(j + t) % L] for t in range(4))
        if None in chunk:
            continue
        R = reset(chunk)
        if not R:
            return False
        if len(R) == 1:
            a, b = next(iter(R))
            for h, x in ((j, a), ((j + 4) % L, b)):
                if cuts.setdefault(h, x) != x:
                    return False
    if not cuts:
        return
    order = [i for i in range(L) if i in cuts]
    tables = []
    for j, z in enumerate(order):
        h = order[(j + 1) % len(order)]
        cols = v[z:h] if z < h else v[z:] + v[:h]
        links = {x for i in cols for x in ends(i)}
        free = sorted(links - given.keys())
        if len(free) > cap:
            return
        fixed = {e: given[e] for e in links if e in given}
        options = []
        for w in product(trits, repeat=len(free)):
            labels = dict(zip(free, w))
            X = fixed | labels
            live = {cuts[z]}
            for i in cols:
                T = step(*row(i, X))
                live = {s for r in live for s, _ in T[r]}
                if not live:
                    break
            if cuts[h] in live:
                options.append(labels)
        if not options:
            return False
        if free:
            tables.append(options)
    return tables


def connect(tables, log):
    by = defaultdict(list)
    for i, T in enumerate(tables):
        for key in T[0]:
            by[key].append(i)
    adj = [defaultdict(list) for _ in tables]
    for key, sites in by.items():
        a, b = sites
        adj[a][b].append(key)
        adj[b][a].append(key)
    if any(len(x) > 2 for x in adj):
        return
    seen = set()
    sol = {}
    lengths = []
    order = [i for count in range(3) for i, ns in enumerate(adj) if len(ns) == count]
    for i in order:
        if i in seen:
            continue
        path = []
        v = i
        while v is not None:
            path.append(v)
            seen.add(v)
            v = next((w for w in adj[v] if w not in seen), None)
        lengths.append(len(path))
        for first in tables[i]:
            parents = []
            live = [first]
            for a, b in pairwise(path):
                links = adj[a][b]
                index = {tuple(r[e] for e in links): r for r in live}
                keep = [
                    (r, index[t])
                    for r in tables[b]
                    if (t := tuple(r[e] for e in links)) in index
                ]
                parents.append({id(r): p for r, p in keep})
                live = [r for r, p in keep]
                if not live:
                    break
            closing = adj[path[-1]].get(i, ())
            last = next(
                (r for r in live if all(r[e] == first[e] for e in closing)), None
            )
            if last is None:
                continue
            sol.update(last)
            for M in reversed(parents):
                last = M[id(last)]
                sol.update(last)
            assert last is first
            break
        else:
            return False
    log.append(("components", len(lengths), max(lengths, default=0), len(by)))
    return sol


def solve(U, k, d, g, h, S, fixed, log, cap=4, *, join=connect):
    n = len(U)
    if n % 2 or k % 2 == 0 or not fixed:
        return
    parity = next(
        (
            a
            for a in range(2)
            if set(fixed) | {g, h} <= {U[i][0] for i in range(a, n, 2)}
        ),
        None,
    )
    if parity is None:
        return
    V = strips(n, k, parity)
    if len(V) < 2:
        return
    unknown = False
    for t in trits:
        u = (-S - t) % 3
        if fixed.get(g, t) != t or fixed.get(h, u) != u:
            continue
        given = fixed | {g: t, h: u}
        tables = []
        for v in V:
            local = segments(v, U, k, d, given, cap)
            if local is None:
                unknown = True
                break
            if local is False:
                break
            tables += local
        else:
            Y = join(tables, log)
            if Y is None:
                unknown = True
                continue
            if Y is False:
                continue
            X = given | Y
            if not all(close(v, U, k, d, X) for v in V):
                raise AssertionError("segment reconstruction failed")
            assert len(X) == 2 * n and all(X[e] == x for e, x in given.items())
            return X
    return None if unknown else False


def read(C, J, log=None, cap=4):
    return recover(C, J, log, cap, backend=solve)
