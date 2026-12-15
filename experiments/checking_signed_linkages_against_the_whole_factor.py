"""A positive alternating linkage on a negative prescribed triple.
Exhaustive fallback is restricted to ten vertices and checks the callback contract.
"""

from itertools import permutations, product
from random import Random

import networkx as nx

from a_false_colour_with_nonnegative_symmetric_pairs import cuts, graphs
from check_unconditioned_three_occurrence_native_sources import transformed
from choosing_one_signed_cover_by_two_matching_parities import read as first, identify
from closing_two_paths_by_extending_prescribed_colours import read, paint, search
from rainbow_matchings_in_the_compact_sat_source import printed_rows
from when_two_wrong_colour_paths_cancel import circulate

I, A, B, C, D, E = permutations(range(3))


def target(n, f, g, h):
    links = [(i, (i + t) % n) for i in range(n) for t in range(3)]
    X, Y = links[f], links[g]
    links[f], links[g] = (X[0], Y[1]), (Y[0], X[1])
    p = {f: C, g: D, h: A}
    return [
        (3 * u + c, 3 * v + d, e)
        for e, (u, v) in enumerate(links)
        for c, d in enumerate(p.get(e, I))
    ]


def matchings(n, E):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(E):
        adj[u].append((v, i))
        adj[v].append((u, i))

    def rec(X, M):
        if not X:
            yield M
            return
        u = min(X)
        for v, i in adj[u]:
            if v in X:
                yield from rec(X - {u, v}, M | {i})

    yield from rec(set(range(n)), set())


def tiny(E, ids):
    n = len(set(v for e in E for v in e))
    if n > 10:
        return None
    J = list(matchings(n, E))
    for P in J:
        if ids[0] not in P or ids[1] in P or ids[2] in P:
            continue
        for Q in J:
            if not P & Q and ids[1] in Q and ids[2] not in Q:
                return [0 if i in P else 1 if i in Q else 2 for i in range(len(E))]
    return False


def link(T):
    # Original names before the private leaves, with the right side offset by five.
    _, G = identify(T)
    H = {e: (u, v) for e, (u, v, _) in enumerate(G) if e not in (4, 10)}
    P, Q = [1, 6, 0, 7], [3, 5, 4, 8]
    leaves = [(u, 10 + i) for i, u in enumerate([1, 7, 3, 8])]
    K = {*leaves, (6, 0), (5, 4), (2, 9)}
    assert H[0] == (0, 5)
    A = nx.Graph(leaves + [e for k, e in H.items() if k])
    assert nx.is_bipartite(A) and nx.is_perfect_matching(A, K)
    assert not set(P) & set(Q)
    X = nx.Graph(list(H.values()))
    for V in P, Q:
        assert V[0] < 5 <= V[-1] and nx.is_path(A, V)
        for k, (u, v) in enumerate(zip(V, V[1:])):
            assert ((u, v) in K or (v, u) in K) == (k % 2 == 1)
            X.remove_edge(u, v)
    assert set(X[1]) == set(X[3]) == {9}
    assert len(nx.max_weight_matching(X, maxcardinality=True)) == 4
    E = [(i, 5 + (i + t) % 5) for i in range(5) for t in range(3)]
    J = list(matchings(10, E))
    D = {0, 4, 10}
    counts = [sum(M & D == {i} for M in J) for i in sorted(D)]
    U = set(range(15))
    L = {
        frozenset(map(frozenset, (p, q, U - p - q))) for p in J for q in J if not p & q
    }
    assert len(J) == 13 and len(L) == 6 and min(counts) > 0
    assert all(any(len(p & D) != 1 for p in R) for R in L)
    assert tiny(E, (0, 4, 10)) is False
    assert {H[i] for i in (0, 7)} == {(0, 5), (2, 9)}
    print("link", P, Q, len(K), len(J), counts, len(L))


def pin(T, e, k, seed):
    rows, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    lit = K[9 * e + 3 * k + 1]
    assert first(rows, lit) is None
    L = []
    x = read(rows, lit, L)
    if len(T) == 45:
        assert x is None and L[-1] == ((1, 1, 1), "outside")
        assert read(rows, lit, backend=tiny) is False
        assert all(first(rows, K[9 * e + 3 * j + 1]) for j in (0, 2))
    else:
        assert x is False
    print("wrong", seed, len(rows), lit, L[-2:])


def comparisons():
    # Index-sensitive multigraph test. Three occurrences between two endpoints.
    E = [(0, 1)] * 3
    assert tiny(E, (2, 1, 0)) == [2, 1, 0]
    assert paint(2, E, {0: 0, 1: 1}, 0) == {0: 0, 1: 1, 2: 2}
    T = target(5, 4, 10, 0)
    link(T)
    assert all(cuts(G) == (len(G), len(G), 0) for G in graphs(T))
    for seed in (37, 38):
        pin(T, 4, 1, seed)
        pin(circulate(14, {1: B, 8: C, 2: A}), 1, 2, seed)
    # Every partition on K3,3 with three chosen transport positions.
    edges = [(u, 3 + v) for u in range(3) for v in range(3)]
    counts = [0, 0, 0]
    for e1, e2, e3 in product(permutations(range(3)), repeat=3):
        twists = {0: e1, 4: e2, 8: e3}
        R = [
            (3 * u + x, 3 * (v - 3) + y, i)
            for i, (u, v) in enumerate(edges)
            for x, y in enumerate(twists.get(i, I))
        ]
        ok = set()
        for a, b, c in product(permutations(range(3)), repeat=3):
            U = [3 * i + x for i, x in enumerate(a + b + c)]
            if len({R[i][1] for i in U}) == 9:
                ok.add(U[0])
        for t in range(3):
            o = search(R, t, [])
            if o is None:
                counts[2] += 1
            else:
                assert bool(o) == (t in ok)
                counts[int(bool(o))] += 1
            assert bool(search(R, t, [], tiny)) == (t in ok)
    print("tiny", counts, sum(counts))


if __name__ == "__main__":
    comparisons()
