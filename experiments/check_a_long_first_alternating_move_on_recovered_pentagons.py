"""From all old edges as the matching, every first flip projects to a long circuit."""
from collections import Counter

import networkx as nx

from check_the_first_short_flip_at_a_cubic_marker import circuit, edge, trace, twisted, rotor
from matching_tips_across_different_coupled_cubic_ring_orders import corrected


def ball(adj, start, radius):
    fringe = set(start)
    seen = set(fringe)
    for _ in range(radius):
        fringe = {y for x in fringe for y in adj[x]} - seen
        seen.update(fringe)
    return seen


def high(girth):
    assert girth >= 4
    n = 4**girth
    half = n // 2
    a = circuit(range(n))
    order = [(3 * i) % n for i in range(n)]
    mate = [(i + half) % n for i in range(n)]
    anchor = (0, half)

    def decomposition():
        assert set(order) == set(range(n)) and mate[0] == half
        assert all(mate[i] >= half and mate[mate[i]] == i for i in range(half))
        b = circuit(order)
        c = {(i, mate[i]) for i in range(half)}
        assert len(a | b | c) == 5 * n // 2
        return b, c

    b, c = decomposition()
    original = a | b | c
    adj = [set() for _ in range(n)]
    for x, y in original:
        adj[x].add(y)
        adj[y].add(x)
    counts = Counter()
    for k in range(3, girth):
        # New edges belong to no cycle of length <=k. Sweep old edges just once.
        for kind, candidates in [('C', c - {anchor}), ('B', b)]:
            for u, v in sorted(candidates):
                if v not in adj[u]:
                    continue
                adj[u].remove(v)
                adj[v].remove(u)
                if v not in ball(adj, [u], k - 1):
                    adj[u].add(v)
                    adj[v].add(u)
                    continue
                counts[k, kind] += 1
                near = ball(adj, [u, v], k - 1)
                assert len(near) < half - 1
                if kind == 'C':
                    x = next(x for x in range(1, half) if x not in near and mate[x] not in near)
                    y = mate[x]
                    assert mate[u] == v
                    mate[u], mate[x] = y, v
                    mate[y], mate[v] = u, x
                    add = [(u, y), (x, v)]
                else:
                    i = order.index(u)
                    if order[(i + 1) % n] != v:
                        i = (i - 1) % n
                        assert order[i] == v
                    j = next(j for j in range(n) if order[j]
                             not in near and order[(j + 1) % n] not in near)
                    x, y = order[j], order[(j + 1) % n]
                    lo, hi = sorted((i, j))
                    add = [(order[lo], order[hi]), (order[lo + 1], order[(hi + 1) % n])]
                    order[lo + 1:hi + 1] = reversed(order[lo + 1:hi + 1])
                adj[x].remove(y)
                adj[y].remove(x)
                for p, q in add:
                    assert p != q and q not in adj[p]
                    adj[p].add(q)
                    adj[q].add(p)
        b, c = decomposition()
        assert all(len(adj[x]) == 5 for x in range(n))
        assert {edge(x, y) for x in range(n) for y in adj[x]} == a | b | c
    return adj, counts


def through(adj, start, limit):
    """Short simple cycles at their least element by a separate path search."""
    stack = [(start,)]
    while stack:
        p = stack.pop()
        if len(p) >= 3 and start in adj[p[-1]] and p[1] < p[-1]:
            yield p
        if len(p) < limit:
            stack.extend(p + (v,) for v in adj[p[-1]] if v > start and v not in p)


def expand(adj):
    n = len(adj)
    g = nx.Graph()
    ports = {}
    for i in range(n):
        nx.add_cycle(g, range(5 * i, 5 * i + 5))
        first = [(i - 1) % n, (i + 1) % n]
        for j, y in enumerate(first + sorted(adj[i] - set(first))):
            ports[i, y] = 5 * i + j
    for (x, y), p in ports.items():
        if x < y:
            g.add_edge(p, ports[y, x])
    return g


def check(girth):
    adj, counts = high(girth)
    n = len(adj)
    assert not any(next(through(adj, x, girth - 1), None) for x in range(n))
    g = expand(adj)
    # Recover using pentagons and the original edge list alone.
    rims = [p for x in g for p in through(g, x, 5)]
    assert len(rims) == n and all(len(p) == 5 for p in rims)
    f = set().union(*(circuit(p) for p in rims))
    assert Counter(x for e in f for x in e) == Counter({x: 2 for x in g})
    assert all(len(g[x]) == 3 for x in g)
    m = {edge(x, y) for x, y in g.edges} - f
    assert len(m) == 5 * n // 2
    assert {edge(x // 5, y // 5) for x, y in m} == {edge(x, y) for x in range(n) for y in adj[x]}
    assert corrected(g) is None
    # Supply the long cycle explicitly. It is not part of the recovery.
    long = circuit([5 * i + j for i in range(n) for j in (0, 1)])
    assert len(long) == 2 * n and long <= m | f and len(long & m) == n
    assert trace(g, f ^ long) == [5 * n]
    print(girth, n, len(g), len(long), sorted(counts.items()), flush=True)


if __name__ == '__main__':
    from check_both_cubic_flow_markers_by_complement_cycles import source
    from coupled_flows_from_the_numbered_prism_marker import CoupledGuard
    from classical_selector_comparisons_on_coupled_flows import SelectorSystem
    for negative in (False, True):
        reader = CoupledGuard.from_clauses(source(negative)[1])
        selectors = SelectorSystem(reader)
        assert selectors.density() == (54, 14, 39)
        assert selectors.core.rank == 18 and selectors.count == (0 if negative else 36)
    for s in (8, 10, 12, 16, 22):
        assert corrected(rotor(s)) is not None
        assert corrected(twisted(s)) is None
    for threshold in (4, 5, 6):
        check(threshold)
