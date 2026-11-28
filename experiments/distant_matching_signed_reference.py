"""Exact controls for a long-distance negative matching and spectral decoding."""

from collections import Counter, deque
from itertools import combinations, product
from random import Random


def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def ball(graph, start, radius, skip=None):
    seen = {start}
    queue = deque([(start, 0)])
    while queue:
        v, distance = queue.popleft()
        if distance == radius:
            continue
        for w in graph[v]:
            if skip and ((v, w) == skip or (w, v) == skip):
                continue
            if w not in seen:
                seen.add(w)
                queue.append((w, distance + 1))
    return seen


def distant_matching(n, edges, radius, seed=()):
    """Complete a legal partial matching. The existence bound uses the degree."""
    graph = adjacency(n, edges)
    matching = set()
    free = set(range(n))

    def insert(u, v):
        assert u in free and v in free and v not in ball(graph, u, radius)
        graph[u].add(v)
        graph[v].add(u)
        matching.add(tuple(sorted((u, v))))
        free.difference_update((u, v))

    for u, v in seed:
        insert(u, v)
    repairs = 0
    while free:
        # If the first free vertex has no legal partner, all free sites fit
        # in its ball. This suffices for the counting bound used by the repair.
        u = min(free)
        near_u = ball(graph, u, radius)
        legal = free - near_u
        if legal:
            insert(u, min(legal))
            continue
        v = min(free - {u})
        forbidden = near_u | ball(graph, v, radius)
        a, b = next(edge for edge in sorted(matching)
                    if edge[0] not in forbidden and edge[1] not in forbidden)
        matching.remove((a, b))
        graph[a].remove(b)
        graph[b].remove(a)
        free.update((a, b))
        insert(u, a)
        insert(v, b)
        repairs += 1

    assert len(matching) * 2 == n
    for u, v in matching:
        assert v not in ball(graph, u, radius, skip=(u, v))
    return sorted(matching), repairs


def product9(a, b):
    """F_9 = F_3[w]/(w^2+1), with x+wy stored as x+3y."""
    y, x = divmod(a, 3)
    v, u = divmod(b, 3)
    return (x * u - y * v) % 3 + 3 * ((x * v + y * u) % 3)


def projective_plane():
    vectors = [(1, a, b) for a, b in product(range(9), repeat=2)]
    vectors += [(0, 1, a) for a in range(9)] + [(0, 0, 1)]

    def incident(point, line):
        terms = [product9(x, y) for x, y in zip(point, line)]
        return sum(t % 3 for t in terms) % 3 == sum(t // 3 for t in terms) % 3 == 0

    size = len(vectors)
    edges = [(i, j + size) for i, point in enumerate(vectors)
             for j, line in enumerate(vectors) if incident(point, line)]
    graph = adjacency(2 * size, edges)
    assert size == 91 and all(len(row) == 10 for row in graph)
    for part in (range(size), range(size, 2 * size)):
        assert all(len(graph[i] & graph[j]) == 1 for i, j in combinations(part, 2))
    return 2 * size, edges


def force_one_repair(n, edges):
    """Match all except two incident vertices using nonincident point-line pairs."""
    graph = adjacency(n, edges)
    half = n // 2
    pinned_line = min(graph[0])
    available_lines = set(range(half, n)) - {pinned_line}
    partners = {}

    def augment(point, visited):
        for line in sorted(available_lines - graph[point]):
            if line in visited:
                continue
            visited.add(line)
            if line not in partners or augment(partners[line], visited):
                partners[line] = point
                return True
        return False

    for point in range(1, half):
        assert augment(point, set())
    assert len(partners) == half - 1
    return sorted((point, line) for line, point in partners.items())


def printed_source(n, positive, negative):
    rng = Random(6807)
    perm = list(range(n))
    rng.shuffle(perm)
    h = [rng.choice((-1, 1)) for _ in range(n)]
    clauses = []
    for coupling, edges in ((1, positive), (-1, negative)):
        for u, v in edges:
            i, j = perm[u], perm[v]
            if rng.getrandbits(1):
                i, j = j, i
            tail = coupling * h[i] * h[j] * (j + 1)
            clauses.extend(((-(i + 1), tail, tail), (i + 1, -tail, -tail)))
    rng.shuffle(clauses)
    return clauses, h


def read_source(n, clauses):
    counts = Counter(clauses)
    signed = [[0] * n for _ in range(n)]
    for (a, b, c), copies in counts.items():
        assert b == c and abs(a) != abs(b)
        assert counts[-a, -b, -c] == copies
        if a < 0:
            i, j = -a - 1, abs(b) - 1
            value = copies if b > 0 else -copies
            signed[i][j] += value
            signed[j][i] += value
    return signed


def decode(signed):
    """Certify rational corank one by a modular minor and an integer null word."""
    n = len(signed)
    prime = 65537
    mat = [[(v - 9 * (i == j)) % prime for j, v in enumerate(row)]
           for i, row in enumerate(signed)]
    pivots = []
    for j in range(n):
        i = len(pivots)
        k = next((k for k in range(i, n) if mat[k][j]), None)
        if k is None:
            continue
        mat[i], mat[k] = mat[k], mat[i]
        inverse = pow(mat[i][j], -1, prime)
        mat[i][j:] = [(x * inverse) % prime for x in mat[i][j:]]
        for k in range(i + 1, n):
            factor = mat[k][j]
            if factor:
                mat[k][j:] = [(x - factor * y) % prime
                              for x, y in zip(mat[k][j:], mat[i][j:])]
        pivots.append(j)
    assert len(pivots) == n - 1
    word = [0] * n
    word[(set(range(n)) - set(pivots)).pop()] = 1
    for i, j in reversed(list(enumerate(pivots))):
        word[j] = -sum(x * y for x, y in zip(mat[i][j + 1:], word[j + 1:])) % prime
    assert set(word) <= {1, prime - 1}
    word = [1 if v == 1 else -1 for v in word]
    assert all(sum(v * x for v, x in zip(row, word)) == 9 * word[i]
               for i, row in enumerate(signed))
    return word


def recover_fixture(n, positive, negative):
    clauses, h = printed_source(n, positive, negative)
    word = decode(read_source(n, clauses))
    assert len(clauses) == 11 * n
    assert all(x * y == word[0] * h[0] for x, y in zip(word, h))
    return clauses, h


def small_ground_words():
    n = 12
    negative = [(i, i + 1) for i in range(0, n, 2)]
    forbidden = set(negative)
    positive = [e for e in combinations(range(n), 2) if e not in forbidden]
    clauses, h = recover_fixture(n, positive, negative)
    costs = Counter()
    for word in product((-1, 1), repeat=n):
        violations = sum(all(word[abs(lit) - 1] * lit < 0 for lit in clause)
                         for clause in clauses)
        k = sum(a != b for a, b in zip(word, h))
        assert n * (violations - n // 2) >= 2 * k * (n - k)
        costs[violations] += 1
    assert min(costs) == 6 and costs[6] == 2


def main():
    n, positive = projective_plane()
    seed = force_one_repair(n, positive)
    negative, repairs = distant_matching(n, positive, 1, seed)
    assert repairs == 1
    recover_fixture(n, positive, negative)
    print(f"Projective plane: {n} sites, {len(positive)} positive edges, "
          f"{len(negative)} negative edges, {repairs} forced repair, "
          f"signed nullity one and exact gauge recovery.")
    lengths = []
    for radius in (2, 3, 4):
        cycle_size = 172
        cycle = [(i, (i + 1) % cycle_size) for i in range(cycle_size)]
        matching, swaps = distant_matching(cycle_size, cycle, radius)
        lengths.append((radius, len(matching), swaps))
    print(f"Cycle geometry (radius, covering matching size, repairs): {lengths}.")
    small_ground_words()
    print("12-site fixture: 4096 raw words, minimum six failed clauses, "
          "two minimizing words, all spectral excess inequalities passed.")


if __name__ == "__main__":
    main()
