"""Exhaust the exact recovery boundary on supports of off-diagonal rays.

Every nonempty simple graph through order six. Precompute partial traces
of every pair of rays, using complex coefficients with unequal magnitudes.
Separately check the weaker trace-kernel test by its actual matrix rank.
"""
from itertools import combinations

import numpy as np


def components(adjacency):
    unseen = set(range(len(adjacency)))
    blocks = []
    while unseen:
        group = set()
        queue = [min(unseen)]
        while queue:
            i = queue.pop()
            if i in unseen:
                unseen.remove(i)
                group.add(i)
                queue.extend(adjacency[i])
        blocks.append(group)
    return blocks


def classification(n, edges):
    # Direct connectedness and two-coloring in the given graph.
    g = [[] for _ in range(n)]
    for i, j in edges:
        g[i].append(j)
        g[j].append(i)
    block = components(g)
    if len(block)>1:
        return "disconnected"
    color = {0: 0}
    todo = [0]
    while todo:
        i = todo.pop()
        for j in g[i]:
            if j not in color:
                color[j] = color[i]^1
                todo.append(j)
            elif color[i] == color[j]:
                return "rigid"
    return "bipartite"


def compressed_units(n, pairs):
    # The coefficient can depend on the edge, both labels and direction.
    vectors = []
    for i, j in pairs:
        z = np.zeros((n, n), complex)
        z[i, j], z[j, i] = 1, (i+1)-1j*(j+1)
        vectors.append(z)
    lookup = []
    for rev in (False, True):
        rays = [x.T if rev else x for x in vectors]
        units = []
        for u, v in combinations(range(len(pairs)), 2):
            reduced = rays[u].T @ rays[v].conj()
            where = np.argwhere(reduced)
            assert len(where) <= 1
            if len(where):
                i, j = map(int, where[0])
                assert i != j
                units.append(((1 << u) | (1 << v), i, j))
        lookup.append(units)
    return lookup


def census(n):
    pairs = list(combinations(range(n), 2))
    lookup = compressed_units(n, pairs)
    totals = dict(rigid=0, bipartite=0, disconnected=0)
    for mask in range(1, 1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        status = classification(n, edges)
        totals[status] += 1
        for units in lookup:
            graph = [[] for _ in range(n)]
            for need, i, j in units:
                if need & mask == need:
                    graph[i].append(j)
                    graph[j].append(i)
            assert (len(components(graph)) == 1) == (status == "rigid")
        # A local bit that is determined on either side is exactly a
        # component of the graph of occupied matrix cells.
        occupied = [[] for _ in range(2*n)]
        for i, j in edges:
            for a, b in ((i, n+j), (j, n+i)):
                occupied[a].append(b)
                occupied[b].append(a)
        groups = components(occupied)
        assert (len(groups) == 1) == (status == "rigid")
        if len(groups) > 1:
            # Ignore a singleton isolate of the double cover. The
            # selected component must include one real occupied cell.
            picked = next(g for g in groups if len(g) > 1)
            bits = [int(i in picked) for i in range(2*n)]
            assert all(bits[i] == bits[n+j] and bits[j] == bits[n+i]
                       for i, j in edges)
            # A send merely copies the receiver bit on support. A
            # forbidden product cell witnesses failure on the full input.
            assert len(set(bits[:n])) == 2 and len(set(bits[n:])) == 2
            assert any(bits[i] != bits[n+j] for i in range(n) for j in range(n))
    print(n, totals)
    return totals


def ranks(k, signs, edges=None):
    if edges is None:
        edges = list(combinations(range(k), 2))
    d = k*len(signs)
    V = np.zeros((len(signs)*len(edges), d, k))
    for s, w in enumerate(signs):
        for p, (i, j) in enumerate(edges):
            z = V[s*len(edges)+p]
            z[k*s+i, j], z[k*s+j, i] = 1, w
    x = np.einsum("ais,bjt->abstij", V, V).reshape(len(V)**2, k*k, d*d)
    tr = x @ np.eye(d).flatten()
    full = x.reshape(len(V)**2, -1)
    omitted = full - tr @ np.linalg.pinv(tr) @ full
    return (int(np.linalg.matrix_rank(tr)), int(np.linalg.matrix_rank(
        omitted.reshape(-1, d*d), tol=1.e-8)))


def main():
    stats = [census(n) for n in range(2, 7)]
    assert sum(sum(r.values()) for r in stats) == 33861
    for sign in (-1, 1):
        assert ranks(3, [sign]) == (9, 0)
        assert ranks(4, [sign]) == (16, 15)
    assert ranks(4, [-1, 1]) == (16, 63)
    cycle = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    assert ranks(5, [-1], cycle)[0] == 15
    print("receiver rank, kernel rank", ranks(3, [-1]),
          ranks(4, [-1]), ranks(4, [-1, 1]), ranks(5, [-1], cycle))


if __name__ == "__main__":
    main()
