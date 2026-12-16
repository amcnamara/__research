"""Check weighted majority sites and a public mate substitution in two signings."""

from itertools import combinations, product
from random import Random

from checking_the_scope_of_one_coordinate_at_a_time import renamed
from choosing_a_safe_pair_by_reusing_one_copy_in_each_chain import checked, image, rule
from recovering_a_source_word_from_one_unary_change import valid


def gates(n):
    for i in range(n):
        for j in range(n):
            # A half-turn swaps the two adjacent lengths
            t = 2 * (i * (n // 2) + j % (n // 2)) + j // (n // 2)
            yield n * n + 2 + t, (i + 1, n + j + 1, 2 * n + (i + j) % n + 1)


def matrix(n):
    assert n % 2 == 0 and n >= 4
    keys = (1, 2)
    H = 2 * n**4
    source = [(i, i + 1, i + 2) for i in (3, 6, 9) if i + 2 <= n]
    F = list(source)
    A = []
    root = {i: (i,) for i in range(1, 3 * n + 1)}
    end = 3 * n
    for size, e in gates(n):
        first = end + 1
        for a, b in combinations(e, 2):
            F.extend([(-a, -b, first), (a, b, -first)])
        for _ in range(size):
            end += 1
            root[end] = e
            if end > first:
                A.append((1 - end, end))
        F.extend([(-end, first, e[0]), (-end, first, -e[0])])
    assert end < H
    A.extend((-i, j) for i in range(end + 1, H + 1) for j in keys)
    A.append((-1, -2))
    return H, F, A, root, source


def bit(x, T):
    return int(2 * sum(x[i] for i in T) > len(T))


def live(n, source, U, V, a, b):
    L = sorted(set(U + V))
    for t in product((0, 1), repeat=len(L)):
        x = {i: int(i > 2) for i in range(1, 3 * n + 1)} | dict(zip(L, t))
        if bit(x, U) == a and bit(x, V) == b and x[1] + x[2] <= 1 and valid(source, x):
            return x
    raise AssertionError((U, V, a, b))


def available(H, B):
    # Compute the full graph on these examples just from the undirected
    # graph of the binary bans. A path forbids one orientation on every
    # pair within it. Only the two keys have degree above two.
    edges = [[] for _ in range(H + 1)]
    for x, y in B:
        edges[abs(x)].append(abs(y))
        edges[abs(y)].append(abs(x))
    u, v = (x for x in range(1, H + 1) if len(edges[x]) > 2)
    dead = set(edges[u]) & set(edges[v])
    assert len(dead) + 1 == len(edges[u]) == len(edges[v])
    groups = {}
    for x in range(1, H + 1):
        if x in groups:
            continue
        todo = [x]
        while todo:
            j = todo.pop()
            if j in groups:
                continue
            groups[j] = x
            todo.extend(edges[j])

    def member(t):
        x, y = t
        return x not in dead and y not in dead and groups[x] != groups[y]

    return member


def signed(n, seed):
    H, F, A, root, source = matrix(n)
    R, B, M = renamed(F, A, H, seed)
    del F, A
    back = {abs(M[i]): i for i in root}

    eligible = available(H, B)
    rng = Random(seed)
    for _ in range(4096):
        t = rng.sample(range(1, H + 1), 2)
        u, v = (back.get(j) for j in t)
        assert eligible(t) == (
            None not in (u, v) and {u, v} != {1, 2} and root[u] != root[v]
        )

    move, P, stats = rule(R, B, eligible)
    i, j, a, b = move
    assert eligible((i, j))
    assert not checked(R, B, P, (i, j, a, 1 - b))
    cost = H - len({abs(P.get(t, t)) for t in range(1, H + 1)})
    assert cost == n * n // 2
    assert stats[2] == cost * 2 and stats[1] == cost
    if n <= 8:
        from choosing_a_satisfiable_pattern_to_forbid_by_signed_leaf_permutations import (
            rule as prior,
        )

        def neighbour(t):
            return next((s for s in range(1, H + 1) if eligible((t, s))), None)

        assert prior(R, B, neighbour) is None
    origins = []
    rivals = {}
    for c, d in product((0, 1), repeat=2):
        u, v = back[i], back[j]
        x = live(n, source, root[u], root[v], c ^ (M[u] < 0), d ^ (M[v] < 0))
        X = {T: bit(x, T) for T in set(root.values())}
        w = {
            abs(M[t]): int(M[t] < 0) ^ (X[root[t]] if t in root else 0)
            for t in range(1, H + 1)
        }
        rivals[c, d] = w
        assert (w[i], w[j]) == (c, d)
        assert valid(R, w) and valid(B, w)
        z = image(P, w)
        assert valid(R, z) and valid(B, z)
        if (c, d) == (a, b):
            assert (z[i], z[j]) != (a, b)
        origins.append(2 * z[i] + z[j])
    assert sorted(origins) == list(range(4))
    # Check the two opposite forced patterns on the same history.
    # Force the first value (a,b), then its complement, and keep the
    # renaming of every target. Two private padding sites can be any
    # other coordinates since the four rows together impose a unit.
    u, v = next(
        (x, y) for x, y in combinations(range(1, 5), 2) if {x, y}.isdisjoint((i, j))
    )
    for sign in (1, -1):
        units = [sign * t * (1 - 2 * (1 - c)) for t, c in ((i, a), (j, b))]
        extra = [
            (t, s * u, r * v) for t in units for s, r in product((-1, 1), repeat=2)
        ]
        T = (a, b) if sign > 0 else (1 - a, 1 - b)
        assert valid(extra, rivals[T]) and not valid(extra, image(P, rivals[T]))
        assert not checked(R + extra, B, P, move)
        assert rule(R + extra, B, eligible) is None
    print("signed", n, H, len(R), len(B), seed, move, stats, cost, origins, flush=True)


def full(n):
    _, _, _, root, source = matrix(n)
    L = list(dict.fromkeys(root.values()))
    hits = 0
    for U, V in combinations(L, 2):
        if {U, V} == {(1,), (2,)}:
            continue
        for a, b in product((0, 1), repeat=2):
            live(n, source, U, V, a, b)
            hits += 1
    print("quotient", n, len(L), hits, flush=True)


if __name__ == "__main__":
    for n in (4, 6, 8, 12, 16):
        full(n)
        for seed in (37, 38):
            signed(n, seed)
