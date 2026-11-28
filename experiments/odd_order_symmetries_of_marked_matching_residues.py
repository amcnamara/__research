"""Perfect matching orbits over F3 and asymmetric masks on a rigid spin cover."""
from collections import defaultdict
from functools import cache
from itertools import combinations, product
from random import Random


def orbits(objects, actions):
    unseen = set(objects)
    parts = []
    while unseen:
        start = min(unseen)
        block = {start}
        pending = [start]
        while pending:
            item = pending.pop()
            for act in actions:
                other = act(item)
                if other not in block:
                    block.add(other)
                    pending.append(other)
        assert block <= unseen
        unseen.difference_update(block)
        parts.append(block)
    return parts


def count(n, edges):
    adjacency = [[] for _ in range(n)]
    for (a, b), weight in edges.items():
        adjacency[a].append((b, weight))
        adjacency[b].append((a, weight))

    @cache
    def extend(remaining):
        if not remaining:
            return 1
        bit = remaining & -remaining
        a = bit.bit_length() - 1
        return sum(w * extend(remaining ^ bit ^ (1 << b))
                   for b, w in adjacency[a] if remaining >> b & 1)

    return extend((1 << n) - 1)


def quotient(n, edges, generators):
    vertices = orbits(range(n), [lambda i, g=g: g[i] for g in generators])
    orbit_of = {i: j for j, part in enumerate(vertices) for i in part}
    parts = orbits(edges, [lambda e, g=g: tuple(sorted((g[e[0]], g[e[1]])))
                           for g in generators])
    out = defaultdict(int)
    for part in parts:
        a, b = next(iter(part))
        i, j = sorted((orbit_of[a], orbit_of[b]))
        assert len({edges[e] for e in part}) == 1
        if i != j and len(vertices[i]) == len(vertices[j]) == len(part):
            out[i, j] += pow(edges[a, b], len(part), 3)
    return len(vertices), {e: w % 3 for e, w in out.items() if w % 3}


def graph_controls():
    n = 10
    perm = [(i // 3) * 3 + (i + 1) % 3 if i < 9 else i for i in range(n)]
    all_edges = list(combinations(range(n), 2))
    parts = orbits(all_edges, [lambda e: tuple(sorted((perm[e[0]], perm[e[1]])))])
    rng = Random(14587)
    checks = 0
    for _ in range(300):
        edges = {}
        for part in parts:
            w = rng.randrange(3)
            if w:
                edges.update((e, w) for e in part)
        small_n, small = quotient(n, edges, [perm])
        assert count(n, edges) % 3 == count(small_n, small) % 3
        checks += 1

    # A noncyclic C3 x C3 acts freely on three-by-three sheets.
    grid = list(product(range(2), range(3), range(3)))
    gens = [[grid.index((side, (a+da) % 3, (b+db) % 3)) for side, a, b in grid]
            for da, db in [(1, 0), (0, 1)]]
    for wts in product(range(3), repeat=3):
        edges = {}
        for a, b in product(range(3), repeat=2):
            for (da, db), weight in zip([(0, 0), (1, 0), (0, 1)], wts):
                if weight:
                    e = (grid.index((0, a, b)), grid.index((1, (a+da) % 3, (b+db) % 3)))
                    edges[e] = weight
        small_n, small = quotient(len(grid), edges, gens)
        assert count(len(grid), edges) % 3 == count(small_n, small) % 3
        assert count(small_n, small) % 3 == sum(wts) % 3
        checks += 1

    # A fixed vertex with its three neighbors rotated. K4 has three matchings.
    tetra = dict.fromkeys(combinations(range(4), 2), 1)
    m, small = quotient(4, tetra, [[0, 2, 3, 1]])
    assert count(4, tetra) == 3 and count(m, small) == 0
    return checks + 1


def words(n, rows):
    patterns = [sum(1 << i for i in set(r)) for r in rows]
    return [x for x in range(1 << n) if all((x & m) not in (0, m) for m in patterns)]


def coefficient(roots, mask):
    return sum((-1)**((v & mask).bit_count() % 2) for v in roots) % 3


def mask_controls():
    block = list(combinations(range(5), 3))[:-1]
    rows = [tuple(5 * j + i for i in r) for r in block for j in range(3)]
    rows.extend((5*j, 5*j+1, 5*((j+1) % 3)+2) for j in range(3))
    quotient_rows = {tuple(i % 5 for i in r) for r in rows}
    base = words(5, quotient_rows)
    lifted = words(15, rows)
    assert len(lifted) == len(base) == 2
    for mask in range(1 << 15):
        projected = (mask ^ (mask >> 5) ^ (mask >> 10)) & 31
        assert coefficient(lifted, mask) == coefficient(base, projected)
    assert coefficient(words(3, [(0, 1, 2)]), 3) == 1
    assert not words(1, [(0, 0, 0)])
    return 1 << 15


if __name__ == '__main__':
    print(f"{graph_controls()} weighted matching quotient controls, including a noncyclic action.")
    print(f"{mask_controls()} asymmetric and symmetric masks checked on one connected rigid cover.")
