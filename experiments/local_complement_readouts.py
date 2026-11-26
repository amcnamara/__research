"""Check affine word transport, terminal twins, and elimination on small graphs."""

from functools import cache
from itertools import combinations
from random import Random


def local_complement(graph, vertex):
    neighbors = graph[vertex]
    return tuple(row ^ (neighbors & ~(1 << i)) if (neighbors >> i) & 1 else row
                 for i, row in enumerate(graph))


def legal(graph, word):
    return all(not ((word >> i) & 1) or (word & row).bit_count() % 2 == 0
               for i, row in enumerate(graph))


def output(rows, word):
    return sum(((row & word).bit_count() % 2) << j for j, row in enumerate(rows))


def delete_vertex(graph, vertex):
    return tuple(delete_bit(row, vertex) for i, row in enumerate(graph) if i != vertex)


def delete_bit(value, position):
    low = (1 << position) - 1
    return value & low | ((value >> 1) & ~low)


def with_twins(graph, rows, target):
    n = len(graph)
    augmented = list(graph) + [0] * (2 * len(rows))
    for j, row in enumerate(rows):
        t = n + 2 * j
        for u in range(n):
            if (row >> u) & 1:
                augmented[u] |= 3 << t
        augmented[t] = augmented[t + 1] = row
        if (target >> j) & 1:
            augmented[t] |= 1 << (t + 1)
            augmented[t + 1] |= 1 << t
    return tuple(augmented)


@cache
def accepts(augmented, n):
    if not n:
        return all(not (augmented[t] >> (t + 1)) & 1 for t in range(0, len(augmented), 2))
    return any(accepts(delete_vertex(candidate, 0), n - 1)
               for candidate in (augmented, local_complement(augmented, 0)))


def run():
    rng = Random(246247)
    graph_count = 0
    words = 0
    decisions = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        graphs = (range(1 << len(pairs)) if n < 5 else
                  rng.sample(range(1 << len(pairs)), 128))
        for mask in graphs:
            graph_count += 1
            graph = [0] * n
            for e, (i, j) in enumerate(pairs):
                if mask >> e & 1:
                    graph[i] |= 1 << j
                    graph[j] |= 1 << i
            graph = tuple(graph)
            rows = tuple(rng.randrange(1 << n) for _ in range(3))
            signatures = {output(rows, x) for x in range(1 << n) if legal(graph, x)}
            for v in range(n):
                new = local_complement(graph, v)
                transformed = tuple(row ^ graph[v] if row >> v & 1 else row for row in rows)
                bias = output(rows, 1 << v)
                for x in range(1 << n):
                    xp = x if (graph[v] & x).bit_count() % 2 else x ^ 1 << v
                    assert legal(graph, x) == legal(new, xp)
                    assert output(rows, x) == (output(transformed, xp) ^ bias)
                    words += 1
                observed = local_complement(with_twins(graph, rows, 0), v)
                for j, rp in enumerate(transformed):
                    t = n + 2 * j
                    assert (observed[t] & ((1 << n) - 1)) == rp
                    assert (observed[t + 1] & ((1 << n) - 1)) == rp
                    assert ((observed[t] >> (t + 1)) & 1) == ((bias >> j) & 1)
            for b in range(1 << len(rows)):
                assert accepts(with_twins(graph, rows, b), n) == (b in signatures)
                decisions += 1
        accepts.cache_clear()
    print(f"{graph_count} graphs, {words} affine transports, {decisions} terminal twin decisions")


if __name__ == '__main__':
    run()
