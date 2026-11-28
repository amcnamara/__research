"""Check the decrease of the Green-function pair sum on literal padded repair steps."""

from fractions import Fraction as F
from itertools import combinations, product

from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def token_graph(model):
    work = model.effective[:model.work_count]
    owner = {abs(v): i for i, r in enumerate(work) for v in r}
    graph = [[] for _ in work]
    doubles = []
    for ports in model.fibers.values():
        if len(ports) > 2:
            raise ValueError("two-occurrence theorem")
        if len(ports) == 2:
            node = len(graph)
            graph.append([])
            doubles.append(ports)
            for port in ports:
                i = owner[port]
                graph[node].append(i)
                graph[i].append(node)
    return graph, doubles


def green(graph):
    n = len(graph)
    mat = []
    for i, neighbors in enumerate(graph):
        left = [F((len(neighbors) if i == j else 0)-neighbors.count(j))+F(1, n) for j in range(n)]
        mat.append(left+[F(i == j) for j in range(n)])
    for i in range(n):
        j = next(j for j in range(i, n) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        scale = mat[i][i]
        mat[i] = [x/scale for x in mat[i]]
        for j in range(n):
            if i != j and mat[j][i]:
                scale = mat[j][i]
                mat[j] = [a-scale*b for a, b in zip(mat[j], mat[i])]
    g = [[x-F(1, n) for x in row[n:]] for row in mat]
    for i, neighbors in enumerate(graph):
        for j in range(n):
            assert sum(g[i][j]-g[k][j] for k in neighbors) == (i == j)-F(1, n)
            assert g[i][j] == g[j][i]
    return g


def atomic_checks(base):
    model = SplitRows(base)
    graph, doubles = token_graph(model)
    g = green(graph)
    ceiling = max(max(row) for row in g)
    states = {}
    for w in product(range(2), repeat=model.clones):
        tags = [i for i, r in enumerate(model.effective[:len(base)]) if failed(r, w)]
        tags.extend(len(base)+j for j, (a, b) in enumerate(doubles) if w[a-1] != w[b-1])
        states[w] = len(tags), sum(ceiling-g[i][j] for i, j in combinations(tags, 2))
    drifts = deletions = 0
    for w, (r, value) in states.items():
        if r < 2:
            continue
        f, moves = model.projected(w)
        assert r == f
        change = 0
        for site, count in moves.items():
            after = list(w)
            if site is not None:
                after[site-1] ^= 1
            s, cost = states[tuple(after)]
            assert s <= r
            deletions += count*int(s < r)
            change += count*(cost-value)
        assert change <= -F(r*(r-1), len(graph))
        drifts += 1
    return drifts, deletions


def main():
    controls = [[(1, 2, 3), (-1, -2, -3)], [(1, 2, 3), (1, -2, 4)],
                [(1, 2, 3), (-1,), (-2,), (-3,)],
                [(1, 2, 3), (1, -4), (2, 4), (-3,)],
                [(1, 2, 3), (-1, 4, 5), (2, -4, 6), (-3, -5, -6)]]
    counts = [atomic_checks(base) for base in controls]
    print(f"{sum(a for a, _ in counts)} exact pair-potential drifts with "
          f"{sum(b for _, b in counts)} count-reducing printed choices")


if __name__ == "__main__":
    main()
