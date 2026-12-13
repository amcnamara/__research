"""Independent sector and short-cycle checks on received cubic graphs."""
from collections import Counter
from random import Random

import networkx as nx

from simultaneous_six_cycle_corrections_for_the_coupled_prism_marker import rotor, recover


def edge(u, v):
    return (min(u, v), max(u, v))


def circuit(seq):
    return frozenset(edge(seq[i - 1], x) for i, x in enumerate(seq))


def internal(s):
    m = s * s
    return circuit(range(m)).union(*(circuit(range(j, j + 5)) for j in range(m, 6 * m, 5)))


def twisted(s):
    """Reorder the external contacts at the first two pentagons, preserving the rings."""
    g = rotor(s)
    keep = internal(s)
    m = s * s
    switch = {m + k: m + j for k, j in enumerate((0, 3, 4, 1, 2, 5, 7, 8, 6, 9))}
    changed = nx.Graph()
    changed.add_edges_from(keep)
    changed.add_edges_from((switch.get(a, a), switch.get(b, b))
                           for a, b in g.edges if edge(a, b) not in keep)
    assert len(g) == len(changed) and all(len(changed[v]) == 3 for v in g)
    return changed


def short_cycles(g, limit):
    """Meet two equal-length paths at their other ends, without any matching labels."""
    cycles = set()
    for v in g:
        q = [(v,)]
        for _ in range(1, 1 + limit // 2):
            q = [p + (z,) for p in q for z in g[p[-1]] if z > v and z not in p]
            ends = {}
            for p in q:
                for r in ends.get(p[-1], []):
                    if set(r[1:-1]).isdisjoint(p[1:-1]):
                        cycles.add(circuit(r + p[-2:0:-1]))
                ends.setdefault(p[-1], []).append(p)
    return cycles


def alternates(c, matching):
    return 2 * len(c & matching) == len(c)


def ten(s):
    m = s * s
    return circuit([0, 1, m + 5, m + 6, m + 5 * (s + 1) + 2, m + 5 *
                   (s + 1) + 1, m + 5 * s + 1, m + 5 * s + 2, m + 1, m])


def six(s, i):
    m = s * s
    a = m + 5 * i
    return circuit([i, i + 1, a + 5, a + 6, a + 1, a])


def trace(g, factor):
    """Price a putative complement by edge incidence and tracing unused edges."""
    adj = {v: [] for v in g}
    for x, y in factor:
        adj[x].append(y)
        adj[y].append(x)
    assert all(len(xs) == 2 for xs in adj.values())
    unseen = set(g)
    lengths = []
    colors = {}
    while unseen:
        first = unseen.pop()
        prev, now = first, adj[first][0]
        colors[edge(prev, now)] = 1
        k = 1
        while now != first:
            unseen.remove(now)
            nxt, = (u for u in adj[now] if u != prev)
            colors[edge(now, nxt)] = 1 + k % 2
            k += 1
            prev, now = now, nxt
        lengths.append(k)
    if all(k % 2 == 0 for k in lengths):
        for v in g:
            assert {colors.get(edge(v, w), 3) for w in g[v]} == {1, 2, 3}
    return sorted(lengths)


def check(s, edit):
    m = s * s
    g = twisted(s) if edit else rotor(s)
    first = internal(s)
    all_edges = {edge(x, y) for x, y in g.edges}
    matching = all_edges - first
    assert trace(g, first) == [5] * m + [m]
    assert Counter(v for e in matching for v in e) == Counter(list(g))
    cycles = short_cycles(g, 10)
    hexes = {c for c in cycles if len(c) == 6}
    expected = {six(s, i) for i in range(2 * edit, m, 2)}
    for i in range(m - s + 1, m - 1, 2):
        z = m + 5 * i
        expected.add(circuit([i, i + 1, z + 5, z + 9, z + 4, z]))
    assert hexes == expected and all(alternates(c, matching) for c in hexes)
    if edit:
        touches = {c for c in cycles if len(c) <= 8 and any(
            m <= x < m + 5 for e in c for x in e)}
        assert touches == {circuit([0, 1, m + 5, m + 6, m + 7, m + 3, m + 4, m])}
        # No pair via neighbors of tips, even without a hub adjacency constraint.
        neighbors = {m + 5 * i + k for i in range(m) for k in (1, 4)}
        assert all(not (set(e) <= neighbors and min(e) < m + 10) for e in matching)
        assert ten(s) in cycles and alternates(ten(s), matching)
        ops = [six(s, i) for i in range(2, m, 2) if i != s] + [ten(s)]
    else:
        ops = [six(s, i) for i in range(0, m, 2)]
    # Randomize flip order: each move absorbs all its untouched pentagons.
    rng = Random(23148 + s)
    rng.shuffle(ops)
    f = first
    remain = m
    for op in ops:
        assert alternates(op, all_edges - f)
        f = f ^ op
        remain -= len(op) // 2 - 1
        assert trace(g, f) == [5] * remain + [6 * m - 5 * remain]
    assert remain == 0
    # The recovered map is checked without giving it the factor, hub or order.
    for _ in range(3):
        image = rng.sample(range(1000000), len(g))
        renamed = nx.relabel_nodes(g, dict(enumerate(image)))
        colored = recover(renamed)
        if edit:
            assert colored is None
            continue
        got = {e: colored[edge(image[e[0]], image[e[1]])] for e in all_edges}
        assert len(got) == len(colored) and {e for e, t in got.items() if t != 3} == f
        assert all({got[edge(x, y)] for y in g[x]} == {1, 2, 3} for x in g)
    print(s, edit, len(g), len(hexes), len(ops), Counter(len(c) for c in cycles))


if __name__ == '__main__':
    for s in (8, 10, 12, 16, 22):
        for edit in (False, True):
            check(s, edit)
