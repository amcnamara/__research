"""Verify the parity exclusion gadget and the ordered tournament construction."""

from functools import cache
from itertools import combinations, permutations


GADGET = [(0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (4, 5)]
PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def adjacency(n, edges):
    rows = [0] * n
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


def choices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def vertex_sets(rows, current, target, used):
    if current == target:
        yield used
        return
    for other in choices(rows[current] & ~used):
        yield from vertex_sets(rows, other, target, used | (1 << other))


def local_counts():
    rows = adjacency(6, GADGET)
    paths = {pair: list(vertex_sets(rows, *pair, 1 << pair[0]))
             for pair in combinations(range(4), 2)}
    singles = [len(p) for p in paths.values()]
    pairs = [sum((x & y) == 0 for x in paths[a] for y in paths[b]) for a, b in PAIRINGS]
    assert singles == [9, 8, 8, 8, 8, 1] and pairs == [4, 0, 0]
    return singles, pairs


def path_count(rows, start, target=None):
    @cache
    def visit(i, used):
        if i == target:
            return 1
        return (target is None) + sum(visit(j, used | (1 << j)) for j in choices(rows[i] & ~used))
    result = visit(start, 1 << start)
    visit.cache_clear()
    return result


def main_and_check(n, arcs):
    # Each gadget uses 0..5 for its internal vertices and 6,7 for its collectors.
    start = 9 * n + 1
    boundary = 8 * n
    edges = [(start, 6), (8 * (n - 1) + 7, boundary)]
    for v in range(n):
        base = 8 * v
        edges.extend((base + i, base + j) for i, j in GADGET)
        edges.extend([(base + 6, base), (base + 7, base + 1),
                      (boundary + v, base + 2), (base + 3, boundary + v + 1),
                      (boundary + v, boundary + v + 1)])
    edges.extend((8 * u + 7, 8 * v + 6) for u, v in arcs)
    return adjacency(start + 1, edges), start, boundary + n


def check_hamiltonian():
    trials = 0
    for n in (2, 3):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            present = {arcs[i] for i in choices(mask)}
            hamiltonian = sum(all(edge in present for edge in zip(path, path[1:]))
                              for middle in permutations(range(1, n - 1))
                              for path in [(0, *middle, n - 1)])
            rows, start, end = main_and_check(n, present)
            actual = path_count(rows, start, end)
            assert (hamiltonian - actual) % 2 == 0
            trials += 1
    return trials


def check_tournaments():
    trials = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        size = 2 * n - 1
        baseline = [sum(1 << j for j in range(i + 1, size)) for i in range(size)]
        for mask in range(1 << len(pairs)):
            edges = [pairs[i] for i in choices(mask)]
            rows = baseline.copy()
            for u, v in edges:
                rows[2 * u] ^= 1 << (2 * v)
                rows[2 * v] ^= 1 << (2 * u)
            assert (path_count(rows, 0) - path_count(adjacency(n, edges), 0, n - 1)) % 2 == 0
            trials += 1
    return trials


if __name__ == "__main__":
    singles, linkages = local_counts()
    print(f"Local path counts {singles}, full linkages {linkages}")
    print(f"{check_hamiltonian()} raw directed-to-undirected compiler checks")
    print(f"{check_tournaments()} raw all-end tournament slope checks")
