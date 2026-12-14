"""Independent exact-one checks for the even matching degree transfer.

Every edge label is an affine form in the source edge variables over F2.
Bit zero denotes a constant. Formal products below keep repeated variables.
"""

from functools import cache
from itertools import combinations
from random import Random

import networkx as nx


@cache
def indicator(k):
    """Recover the multilinear violation polynomial from its truth table."""
    a = [int(w.bit_count() != 1) for w in range(1 << k)]
    for i in range(k):
        for w in range(1 << k):
            if w >> i & 1:
                a[w] ^= a[w ^ (1 << i)]
    return {tuple(i for i in range(k) if w >> i & 1) for w, v in enumerate(a) if v}


def expand(terms, labels):
    out = set()
    for term in terms:
        product = {()}
        for i in term:
            new = set()
            for old in product:
                a = labels[i]
                while a:
                    j = (a & -a).bit_length() - 1
                    new ^= {tuple(sorted((*old, j))) if j else old}
                    a &= a - 1
            product = new
        out ^= product
    return out


def at_least(indices):
    return {s for k in range(len(indices) + 1) for s in combinations(sorted(indices), k)}


def local_tests():
    for d in range(1, 11):
        P = indicator(d)
        assert P == {()} | {s for k in range(1, d + 1, 2) for s in combinations(range(d), k)}
        xs = [1 << j for j in range(1, d + 1)]
        L = expand(P, xs) ^ at_least(range(1, d + 1))
        H = expand(indicator(d + 1), xs + [1 + sum(xs)])
        assert all(len(set(t)) >= 2 for t in H | L)
        if d in (3, 10):
            print("degree, hole, pigeon", d, len(H), len(L))
        for w in range(1 << d):
            k = w.bit_count()
            for top in range(2):
                value = w | (top << d)
                assert sum(all(value >> j & 1 for j in term) for term in indicator(d + 1)) % 2 == (
                    k + top != 1
                )
            if k <= 1:
                assert k + (1 ^ (k % 2)) == 1 and k + (k % 2) != 1
                for other in (0, 1):
                    assert (k + (1 ^ other) != 1) == (k != other)
    assert (3 % 2 == 1) and indicator(3) == {(), (0,), (1,), (2,), (0, 1, 2)}


def twin(h, n, edges):
    """First h sites on each copy index pigeons, the remaining n holes."""
    assert len(set(edges)) == len(edges)
    D = nx.Graph()
    labels = {}
    for a in (0, h + n):
        for i in range(h + n):
            labels[a + i] = []
            D.add_node(a + i, source=labels[a + i], pigeon=i < h)
        for j, (u, v) in enumerate(edges, 1):
            assert 0 <= u < h and 0 <= v < n
            for t in (a + u, a + h + v):
                labels[t].append(j)
            D.add_edge(a + u, a + h + v, mask=1 << j)
    assert all(1 <= len(indices) <= 3 for indices in labels.values())
    for i in range(h, h + n):
        D.add_edge(i, i + h + n, mask=1 + sum(1 << j for j in labels[i]))
    return D


def path_split(D):
    P = nx.Graph()
    end = {}
    for u, data in D.nodes(data=True):
        at = len(P)
        dest = sorted(D[u])
        y = [D[u][v]["mask"] for v in dest]
        P.add_nodes_from(range(at, at + 2 * len(y) - 1), **data)
        for i, v in enumerate(dest):
            end[u, v] = at + 2 * i
            if i + 1 < len(y):
                right = left = 0
                for bit in y[i + 1 :]:
                    right ^= bit
                for bit in y[: i + 1]:
                    left ^= bit
                P.add_edge(at + 2 * i, at + 2 * i + 1, mask=right)
                P.add_edge(at + 2 * i + 1, at + 2 * i + 2, mask=left)
    for u, v, data in D.edges(data=True):
        P.add_edge(end[u, v], end[v, u], **data)
    return P


def cubic(P):
    C = P.copy()
    groups = [
        [u for u in sorted(component) for _ in range(3 - P.degree(u))]
        for component in nx.connected_components(P)
    ]
    assert all(len(g) >= 2 and len(g) % 2 == 0 for g in groups)
    pairs = [(g[0], groups[i - 1][1]) for i, g in enumerate(groups)]
    for g in groups:
        pairs.extend(zip(g[2::2], g[3::2], strict=True))
    for u, v in pairs:
        a = len(C)
        C.add_edge(a, a + 1, mask=0)
        for j, site in enumerate((u, v)):
            b = a + 2 + 5 * j
            C.add_edge(site, a + j, mask=0)
            C.add_edge(a + j, b, mask=1)
            C.add_edge(b, b + 1, mask=0)
            C.add_edge(b, b + 2, mask=0)
            for i, k in combinations(range(1, 5), 2):
                if (i, k) != (1, 2):
                    C.add_edge(b + i, b + k, mask=int(k - i == 2))
    return C


def check_lines(G):
    max_residual = 0
    for u, data in G.nodes(data=True):
        y = [v["mask"] for v in G[u].values()]
        terms = expand(indicator(len(y)), y)
        if data.get("pigeon"):
            terms ^= at_least(data["source"])
        for term in terms:
            assert len(term) <= 3 and 2 <= len(set(term)) and set(term) <= set(data["source"])
        max_residual = max(max_residual, len(terms))
    for _, _, a in G.edges(data="mask"):
        terms = expand([(0, 0), (0,)], [a])
        fields = {(i,) * k for i in range(1, a.bit_length()) if a >> i & 1 for k in (1, 2)}
        assert terms == fields
    return max_residual


def false_parity_solution(C):
    load = [0] * len(C)
    for u, v in reversed(list(nx.dfs_edges(C, source=0))):
        if load[v] % 2 == 0:
            load[v] += 1
            load[u] += 1
    assert set(load) == {1, 3}
    return load.count(3)


def check(h, n, edges):
    D = twin(h, n, edges)
    P = path_split(D)
    C = cubic(P)
    assert all(
        nx.is_bipartite(G) and all(len(comp) % 2 == 0 for comp in nx.connected_components(G))
        for G in (D, P)
    )
    assert nx.is_connected(C) and set(dict(C.degree()).values()) == {3}
    assert not nx.number_of_selfloops(C)
    m = len(edges)
    if h == n + 1:
        assert (len(P), P.size(), len(C), C.size()) == (
            8 * m - 2,
            10 * m - 3 * n - 4,
            32 * m + 36 * n + 10,
            48 * m + 54 * n + 15,
        )
    residual = [check_lines(G) for G in (D, P, C)]
    # All these controls have a source matching saturating the holes.
    assert h in (n, n + 1)
    for G in (D, P, C):
        matched = nx.max_weight_matching(G, maxcardinality=True)
        assert len(G) - 2 * len(matched) == 2 * (h - n)
    print(
        "h,n,m,components,N,M,max terms,bad parity",
        h,
        n,
        m,
        nx.number_connected_components(D),
        len(C),
        C.size(),
        residual,
        false_parity_solution(C) if h > n else "-",
    )
    return C


def sample(n, seed):
    rng = Random(seed)
    v = range(n + 1)
    return sorted({(i, j) for _ in range(3) for i, j in enumerate(rng.sample(v, n + 1)) if j < n})


if __name__ == "__main__":
    local_tests()
    check(2, 1, [(0, 0), (1, 0)])
    check(3, 2, [(0, 0), (1, 0), (2, 1)])
    for n in (3, 7, 11):
        check(n + 1, n, sample(n, 17))
    check(2, 2, [(0, 0), (1, 1)])
    check(3, 3, [(i, j) for i in range(3) for j in range(3)])
