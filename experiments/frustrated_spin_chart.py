"""Check hidden signed charts and the growing distant-matching construction on MGG graphs."""

from collections import deque
from fractions import Fraction as F
from itertools import product


N = 6
ONES = (1,) * N
SPINS = tuple(product((1, -1), repeat=N))
# Fundamental frequency of the six-cycle, scaled to integer coordinates.
MODE = (2, 1, -1, -2, -1, 1)


def matrix(f):
    return [[f(i, j) for j in range(N)] for i in range(N)]


PROJECTOR = matrix(lambda i, j: int(i == j) - F(1, N))


def positive_semidefinite(a):
    """Exact Schur-complement test, including singular pivots."""
    m = [list(map(F, row)) for row in a]
    for i in range(N):
        pivot = m[i][i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(m[i][j] for j in range(i + 1, N)):
                return False
            continue
        for j in range(i + 1, N):
            for k in range(j, N):
                m[j][k] -= m[i][j] * m[i][k] / pivot
                m[k][j] = m[j][k]
    return True


def edges(hidden, mate):
    base = [(i, (i + 1) % N, 1, 6) for i in range(N)]
    base += [(i, i + N // 2, mate, 1) for i in range(N // 2)]
    return [(i, j, sign * hidden[i] * hidden[j], w) for i, j, sign, w in base]


def encoded_clauses(graph):
    # Each row denotes a binary clause by the unique pair of spin values it forbids.
    return [(i, j, si, sj) for i, j, s, w in graph for _ in range(w)
            for si, sj in product((1, -1), repeat=2) if si * sj != s]


def laplacian(graph, hidden):
    a = matrix(lambda i, j: 0)
    for i, j, s, w in graph:
        signed = w * s * hidden[i] * hidden[j]
        a[i][i] += signed
        a[j][j] += signed
        a[i][j] -= signed
        a[j][i] -= signed
    return a


def inner(a, b):
    return sum(a[i][j] * b[i][j] for i in range(N) for j in range(N))


def near_gram(hidden):
    # Mix the optimum with a rank-two Gram having rational unit vectors.
    vectors = ((5, 0), (3, 4), (0, 5), (-3, 4), (-5, 0), (3, -4))
    def entry(i, j):
        dot = sum(x * y for x, y in zip(vectors[i], vectors[j]))
        return hidden[i] * hidden[j] * (F(63, 64) + F(dot, 64 * 25))
    return matrix(entry)


def check_chart(hidden, mate):
    graph = edges(hidden, mate)
    clauses = encoded_clauses(graph)
    assert len(clauses) == 78
    signed = laplacian(graph, hidden)
    score = sum(w for i, j, s, w in graph if hidden[i] * hidden[j] != s)
    gamma = 4 if mate == -1 else 8
    assert score == (3 if mate == -1 else 0)
    assert all(sum(row) == 0 for row in signed)
    assert positive_semidefinite(matrix(lambda i, j: signed[i][j] - gamma * PROJECTOR[i][j]))
    assert sum(MODE) == 0
    assert [sum(row[j] * MODE[j] for j in range(N)) for row in signed] == [gamma * x for x in MODE]
    assert not positive_semidefinite(matrix(lambda i, j: signed[i][j] - (gamma + F(1, 10)) * PROJECTOR[i][j]))
    wrong = (hidden[0], -hidden[1], *hidden[2:])
    assert not positive_semidefinite(laplacian(graph, wrong))

    minima = set()
    margins = []
    for word in SPINS:
        flip = tuple(a * b for a, b in zip(hidden, word))
        distance = flip.count(-1)
        cost = sum(w for i, j, s, w in graph if word[i] * word[j] != s)
        assert cost == sum((word[i], word[j]) == (si, sj) for i, j, si, sj in clauses)
        cut = sum(w * s * hidden[i] * hidden[j] for i, j, s, w in graph if flip[i] != flip[j])
        quadratic = sum(signed[i][j] * flip[i] * flip[j] for i in range(N) for j in range(N))
        assert cost - score == cut and 4 * cut == quadratic
        assert cut >= F(gamma * distance * (N - distance), N)
        if distance <= N // 2:
            assert 2 * cut >= gamma * distance
            if distance:
                margins.append(F(cut, distance))
        if cost == score:
            minima.add(word)
    assert minima == {hidden, tuple(-v for v in hidden)}

    gram = near_gram(hidden)
    assert positive_semidefinite(gram) and all(gram[i][i] == 1 for i in range(N))
    y = matrix(lambda i, j: hidden[i] * hidden[j] * gram[i][j])
    gram_cost = sum(w * (1 - s * gram[i][j]) / 2 for i, j, s, w in graph)
    gap = gram_cost - score
    assert 0 < gap < F(gamma, 4)
    assert 4 * gap == inner(signed, y) >= gamma * inner(PROJECTOR, y)
    assert all(1 - y[i][j] <= inner(PROJECTOR, y) for i in range(N) for j in range(N))
    for i in range(N):
        recovered = tuple(1 if entry > 0 else -1 for entry in gram[i])
        assert recovered == tuple(hidden[i] * v for v in hidden)
    return min(margins)


def mgg_neighbors(side):
    """Distances use simple adjacency because parallel base equalities have the same sign."""
    neighbors = [set() for _ in range(side * side)]
    for x, y in product(range(side), repeat=2):
        u = side * x + y
        for shift in (0, 1):
            for row, column in ((x + 2*y + shift, y), (x, y + 2*x + shift)):
                v = side * (row % side) + column % side
                if u != v:
                    neighbors[u].add(v)
                    neighbors[v].add(u)
    return neighbors


def ball(graph, root, radius):
    seen = {root}
    frontier = seen.copy()
    for _ in range(radius):
        frontier = {v for u in frontier for v in graph[u]} - seen
        seen.update(frontier)
    return seen


def distant_matching(base, radius):
    graph = [row.copy() for row in base]
    unmatched = set(range(len(base)))
    matching = set()
    while unmatched:
        for u in sorted(unmatched):
            candidates = unmatched - ball(graph, u, radius)
            if candidates:
                v = min(candidates)
                break
        else:
            break
        matching.add((min(u, v), max(u, v)))
        graph[u].add(v)
        graph[v].add(u)
        unmatched.difference_update((u, v))
    assert all(unmatched <= ball(graph, u, radius) for u in unmatched)
    assert 2 * len(matching) == len(base) - len(unmatched)
    return graph, matching


def shortest_contradictory_cycle(graph, negative):
    # Gauge all input signs to hide the reference; closed-walk signs are invariant.
    cover = [[] for _ in range(2 * len(graph))]
    for u, row in enumerate(graph):
        for v in row:
            if u >= v:
                continue
            sign_bit = ((u.bit_count() ^ v.bit_count()) & 1) ^ ((u, v) in negative)
            for parity in (0, 1):
                a, b = 2 * u + parity, 2 * v + (parity ^ sign_bit)
                cover[a].append(b)
                cover[b].append(a)
    best = None
    for u in range(len(graph)):
        start = 2 * u
        distance = [-1] * len(cover)
        distance[start] = 0
        queue = deque([start])
        while queue:
            a = queue.popleft()
            if a == start + 1:
                best = distance[a] if best is None else min(best, distance[a])
                break
            for b in cover[a]:
                if distance[b] < 0:
                    distance[b] = distance[a] + 1
                    queue.append(b)
    return best


def check_growing_graph(side, radius):
    base = mgg_neighbors(side)
    graph, matching = distant_matching(base, radius)
    minimum = shortest_contradictory_cycle(graph, matching)
    assert matching and minimum >= radius + 2
    assert shortest_contradictory_cycle(graph, set()) is None
    print(f"MGG {side}x{side}: n={len(base)}, insertion distance >{radius}, "
          f"matching={len(matching)}, shortest contradictory cycle={minimum}.")


if __name__ == "__main__":
    charts = [x for x in SPINS if x[0] == 1]
    for mate, expected in ((-1, 3), (1, 5)):
        assert all(check_chart(hidden, mate) == expected for hidden in charts)
    count = 2 * len(charts)
    print(f"{count} gauged graphs, {count * len(SPINS)} raw-clause/cut identities, "
          f"{count} sharp Laplacian certificates, {count} near-optimal rational Grams, "
          f"{count * N} recovered rows. Majority margins per flipped bit: frustrated 3, matched 5.")
    for side, radius in ((8, 2), (12, 3), (16, 4)):
        check_growing_graph(side, radius)
