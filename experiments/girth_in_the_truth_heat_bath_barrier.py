"""Print the connected barrier with a high-girth backbone and locally filter new clauses."""

from collections import Counter, deque
from itertools import combinations
from random import Random

from linear_truth_barrier import LAYERS, POSITIVE


def ball(graph, start, radius):
    reached = {start}
    current = {start}
    for _ in range(radius):
        current = {v for u in current for v in graph[u]}-reached
        reached.update(current)
        if not current:
            break
    return reached


def cubic_stars(n, half_girth):
    if n < 6 or n % 6 or half_girth < 2:
        raise ValueError("expected a multiple of six and a half-girth of at least two")
    h = 2*n//3
    if h <= half_girth:
        raise ValueError("the initial Hamiltonian cycle is too short")
    graph = [{(v-1) % h, (v+1) % h} for v in range(h)]
    chords = {}
    unmatched = set(range(h))
    switches = 0

    def join(u, v):
        graph[u].add(v)
        graph[v].add(u)
        chords[u], chords[v] = v, u

    while unmatched:
        x = min(unmatched)
        unmatched.remove(x)
        nearby = ball(graph, x, half_girth)
        far = unmatched-nearby
        if far:
            y = min(far)
            join(x, y)
        else:
            y = min(unmatched)
            avoid = nearby | ball(graph, y, half_girth)
            safe = next(((u, v) for u, v in chords.items() if u < v and u not in avoid and v not in avoid), None)
            if safe is None:
                raise ValueError("increase the number of backbone variables for the specified girth")
            u, v = safe
            graph[u].remove(v)
            graph[v].remove(u)
            join(x, u)
            join(y, v)
            switches += 1
        unmatched.remove(y)

    edges = [(u, v) for u, neighbors in enumerate(graph) for v in sorted(neighbors) if u < v]
    stars = [[] for _ in graph]
    for j, (u, v) in enumerate(edges, 1):
        stars[u].append(j)
        stars[v].append(j)
    assert len(edges) == n
    return [tuple(row) for row in stars], switches


def high_girth_formula(n, half_girth, rng, layers=LAYERS, positive=POSITIVE):
    if not 0 <= positive <= layers:
        raise ValueError("invalid matching counts")
    rows, switches = cubic_stars(n, half_girth)
    primal = [set() for _ in range(n+1)]

    def connect(row):
        for u, v in combinations(map(abs, row), 2):
            primal[u].add(v)
            primal[v].add(u)

    for row in rows:
        connect(row)
    dropped = 0
    for layer in range(layers):
        order = list(range(1, n+1))
        rng.shuffle(order)
        for j in range(0, n, 3):
            a, b, c = order[j:j+3]
            first = ball(primal, a, half_girth-1)
            if b in first or c in first or c in ball(primal, b, half_girth-1):
                dropped += 1
                continue
            row = (a, b, c) if layer < positive else (-a, -b, c)
            rows.append(row)
            connect(row)
    return rows, dropped, switches


def incidence_girth(n, rows):
    graph = [[] for _ in range(n+len(rows))]
    for j, row in enumerate(rows, n):
        for v in map(abs, row):
            graph[v-1].append(j)
            graph[j].append(v-1)
    best = len(graph)+1
    for root in range(n):
        dist = {root: 0}
        queue = deque([(root, -1)])
        while queue:
            v, parent = queue.popleft()
            if 2*dist[v] >= best:
                continue
            for u in graph[v]:
                if u not in dist:
                    dist[u] = dist[v]+1
                    queue.append((u, v))
                elif u != parent:
                    best = min(best, dist[v]+dist[u]+1)
    return best


if __name__ == '__main__':
    rng = Random(913078)
    examples = []
    for n, g, d in ((90, 3, 3), (180, 4, 4), (600, 5, 4), (900, 6, 5)):
        rows, drops, swaps = high_girth_formula(n, g, rng, d, 1)
        degrees = Counter(v for row in rows for v in map(abs, row))
        actual = incidence_girth(n, rows)
        assert len(degrees) == n and min(degrees.values()) >= 2 and max(degrees.values()) <= d+2
        assert actual > 2*g and len(rows) == 2*n//3+d*n//3-drops
        assert all(any(v > 0 for v in row) for row in rows)
        examples.append((n, len(rows), actual, drops, swaps))
    # Trigger the final pair switch also on a short graph with a large forbidden neighborhood.
    switched = 0
    for n in range(48, 360, 6):
        _, count = cubic_stars(n, 4)
        switched += count
    assert switched > 0
    print("variables, retained rows, incidence girth, deleted rows, chord switches:", examples)
    print("additional deterministic backbone switches:", switched)
