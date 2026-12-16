"""Independent terminal-graph control for the static lower bound.

Cover every connected unicyclic graph in NetworkX's atlas (orders 3..7),
and every signing modulo independent complements of the vertex labels.
No requirement that the signs can be attained by a particular reader.
"""

from collections import Counter
from itertools import combinations, pairwise, product

import networkx as nx


def layouts(G):
    # Direct all arms towards their unique root on the cycle.
    (cycle,) = nx.cycle_basis(G)
    C = set(cycle)
    idx = {u: i for i, u in enumerate(cycle)}
    z = len(cycle)
    toward = {u: (cycle[(i + 1) % z], cycle[i - 1]) for u, i in idx.items()}
    arms = G.copy()
    arms.remove_edges_from(pairwise(cycle + cycle[:1]))
    maps = {}
    down = {}
    for u in C:
        for v, p in nx.single_source_shortest_path(arms, u).items():
            maps[v] = u
            down[v] = p
    forests = {}
    for d in C:
        other = set(G) - {i for i in G if maps[i] == d}
        forests[d] = G.subgraph(other).copy()
    trials = {}
    for e in [None, *pairwise(cycle + cycle[:1])]:
        start = G.copy()
        if e:
            start.remove_edge(*e)
        sets = []
        for marks in combinations(G, 3):
            # Two comparable marks are tested separately by the
            # inward signs on their connecting path.
            inner = [
                (a, b)
                for a, b in combinations(marks, 2)
                if a in down[b] or b in down[a]
            ]
            if inner:
                p = nx.shortest_path(arms, *inner[0])
                sets.append((None, [(p[0], p[1]), (p[-1], p[-2])]))
                continue
            joints = [u for u in marks if u in C]
            ask = {u: down[u][-2] if u not in C else toward[u][0] for u in marks}
            if len(joints) >= 2:
                p = nx.shortest_path(start, joints[0], joints[1])
                ask[p[0]] = p[1]
                ask[p[-1]] = p[-2]
            sets.append(({maps[u] for u in marks}, list(ask.items())))
        trials[e] = sets
    return toward, maps, forests, trials


def signs(G):
    # Fix the first incident sign to zero at each vertex.
    fixed = {(u, min(G[u])) for u in G}
    free = sorted(set(G.to_directed().edges) - fixed)
    assert len(free) == len(G)
    for line in product(range(2), repeat=len(free)):
        yield {**dict.fromkeys(fixed, 0), **dict(zip(free, line, strict=True))}


def run(G, ct):
    n = len(G)
    U = (1 << (1 << n)) - 1
    masks = {
        (j, b): sum(1 << s for s in range(1 << n) if s >> j & 1 == b)
        for j in range(n)
        for b in range(2)
    }
    toward, maps, forests, tests = layouts(G)

    def terminal(pos):
        assert pos
        return all(
            not all(
                pos & masks[i, x] & masks[j, y] for x, y in product(range(2), repeat=2)
            )
            for i, j in combinations(range(n), 2)
        )

    for S in signs(G):
        ct["signs"] += 1

        def selected(u, v, S=S):
            return masks[u, S[u, v]]

        def allowed(e):
            words = U
            for u, v in G.edges():
                if e in ((u, v), (v, u)):
                    continue
                words &= ~(selected(u, v) & selected(v, u))
            return words

        full = allowed(None)
        active = {u for u, (i, j) in toward.items() if S[u, i] == S[u, j]}
        if terminal(full):
            ct["terminal"] += 1
            for d in active:
                ct["protect"] += 1
                path = forests[d]
                assert nx.is_tree(path)
                assert all(
                    len({S[u, v] for v in path[u]}) == len(path[u]) for u in path
                )
                blocked = full & ~selected(d, toward[d][0])
                assert blocked
                for u in G:
                    if maps[u] == d:
                        assert not all(blocked & masks[u, b] for b in range(2))
                    else:
                        assert all(blocked & masks[u, b] for b in range(2))
            for e, sets in tests.items():
                for roots, ask in sets:
                    if roots is not None and not active <= roots:
                        continue
                    match = full
                    for u, v in ask:
                        match &= selected(u, v)
                    if not match:
                        ct["toward"] += 1
                    assert not match
        for e, sets in tests.items():
            if not e:
                continue
            early = allowed(e)
            if terminal(early):
                ct["early"] += 1
                for _, ask in sets:
                    match = early
                    for u, v in ask:
                        match &= selected(u, v)
                    assert not match


if __name__ == "__main__":
    ct = Counter()
    for g in nx.graph_atlas_g():
        if 3 <= len(g) == g.number_of_edges() and nx.is_connected(g):
            ct["graphs"] += 1
            run(g, ct)
    print(ct)
