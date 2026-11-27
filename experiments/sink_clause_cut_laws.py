"""Exact sink law, threshold sampler and split-Fano controls on raw cubic inputs."""
from fractions import Fraction
from itertools import combinations, product


def lost_vertices(n, edges, heads):
    sinks = set(range(n))
    for (a, b), head in zip(edges, heads):
        assert head in (a, b)
        sinks.discard(b if head == a else a)
    return frozenset(sinks)


def orientation(n, edges, sinks):
    neighbors = [[] for _ in range(n)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    heads = {}

    def direct(a, b):
        edge = tuple(sorted((a, b)))
        assert heads.get(edge, b) == b
        heads[edge] = b

    roots = set(sinks)
    if roots:
        for b in roots:
            for a in neighbors[b]:
                direct(a, b)
    else:
        # A non-backtracking walk in a finite cubic graph first repeats on a cycle.
        walk = [0]
        while True:
            current = walk[-1]
            nxt = next(v for v in neighbors[current] if len(walk) == 1 or v != walk[-2])
            if nxt in walk:
                cycle = walk[walk.index(nxt):]
                break
            walk.append(nxt)
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            direct(a, b)
        roots.update(cycle)
    queue = list(roots)
    reached = roots.copy()
    for b in queue:
        for a in neighbors[b]:
            if a not in reached:
                direct(a, b)
                reached.add(a)
                queue.append(a)
    assert len(reached) == n
    return [heads.get(tuple(sorted(edge)), edge[0]) for edge in edges]


def graph_check(n, edges):
    reachable = {lost_vertices(n, edges, heads) for heads in product(*edges)}
    independent = set()
    for mask in range(1 << n):
        vertices = frozenset(i for i in range(n) if mask & (1 << i))
        if not any(a in vertices and b in vertices for a, b in edges):
            independent.add(vertices)
            assert lost_vertices(n, edges, orientation(n, edges, vertices)) == vertices
    assert reachable == independent
    return len(independent)


def threshold_checks(edges):
    grid = [Fraction(i, 3) for i in range(4)]
    count = 0
    for p in product(grid, repeat=6):
        if any(p[a] + p[b] > 1 for a, b in edges):
            continue
        boundaries = sorted({0, 1, *p[:3], *(1 - q for q in p[3:])})
        means = [0] * 6
        for left, right in zip(boundaries, boundaries[1:]):
            sinks = {i for i in range(3) if left < p[i]}
            sinks.update(i for i in range(3, 6) if left >= 1 - p[i])
            actual = lost_vertices(6, edges, orientation(6, edges, sinks))
            for i in actual:
                means[i] += right - left
        assert tuple(means) == p
        count += 1
    return count


def span(vectors):
    members = {0}
    for vector in vectors:
        members |= {v ^ vector for v in members}
    return members


def fano_checks():
    masks = set(range(1, 8))
    count = 0
    for size in range(1, 7):
        for group in combinations(masks, size):
            assert len(span(group) & span(masks - set(group))) >= 2
            count += 1
    return count


if __name__ == '__main__':
    complete = list(combinations(range(4), 2))
    bipartite = list(product(range(3), range(3, 6)))
    cube = [(x, x ^ bit) for x in range(8) for bit in (1, 2, 4) if not x & bit]
    prism = [(i, (i + 1) % 3) for i in range(3)]
    prism += [(a + 3, b + 3) for a, b in prism] + [(i, i + 3) for i in range(3)]
    graphs = [(4, complete), (6, bipartite), (8, cube), (6, prism)]
    controls = sum(graph_check(n, edges) for n, edges in graphs)
    total = sum(2 ** len(edges) for _, edges in graphs)
    print(f'{total} orientations, {controls} independent sets, '
          f'{threshold_checks(bipartite)} feasible rational tables, {fano_checks()} Fano splits')
