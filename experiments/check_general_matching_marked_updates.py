"""Check local moves, marked observables, and rebalancing by exact small-state sums."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod
from random import Random

import networkx as nx

from general_graph_perfect_matching_counts_for_prism_ports import (
    annealed_count, complete_weights, exchange_cycles, ordered, switch_pair,
    update_estimates, update_pair, virtual_divisor,
)


def perfect(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *others = sorted(vertices)
    for second in others:
        for rest in perfect(vertices - {first, second}):
            yield rest | {(first, second)}


def mass(matching, weights):
    return prod(weights[e] for e in matching)


def local_moves():
    states = list(perfect(set(range(6))))
    edges = tuple(combinations(range(6), 2))
    weights = {e: Fraction(3 + j % 6, 3) for j, e in enumerate(edges)}
    lower = {e: min(a, Fraction(5, 4)) for e, a in weights.items()}
    rows = {}
    rng = Random(7106)
    for x, y in product(states, repeat=2):
        row = Counter({(x, y): Fraction(1, 3)})
        for u, v in combinations(sorted(x), 2):
            for flip in (False, True):
                row[switch_pair(x, u, v, flip), y] += Fraction(1, 18)
        cycles = exchange_cycles(x, y)
        for cycle in cycles:
            row[x ^ cycle, y ^ cycle] += Fraction(1, 3 * len(cycles))
        if not cycles:
            row[x, y] += Fraction(1, 3)
        assert sum(row.values()) == 1 and update_pair(x, y, weights, lower, rng) in row
        rows[x, y] = row
    for current, row in rows.items():
        for proposal, chance in row.items():
            assert chance == rows[proposal][current]
    # At eight vertices the two possible cycle swaps must both be offered.
    a = frozenset({(0, 1), (2, 3), (4, 5), (6, 7)})
    b = frozenset({(0, 2), (1, 3), (4, 6), (5, 7)})
    assert sorted(map(len, exchange_cycles(a, b))) == [4, 4]
    print("states and symmetric elementary proposals", len(rows), sum(map(len, rows.values())))


def marked_means(allowed, n, steps):
    vertices = set(range(n))
    edges = tuple(combinations(range(n), 2))
    states = list(perfect(vertices))
    divisor = virtual_divisor(n)
    multiplier = Fraction(n, n + 1)
    scales = [Fraction(1, isqrt(n - 1))] * n
    prior = len(states)
    for stage in range(steps):
        weights = {(i, j): scales[i] * scales[j] * multiplier**(stage * int((i, j) not in allowed))
                   for i, j in edges}
        bound, completed = complete_weights(n, weights)
        total = sum(mass(m, completed) for m in states)
        real = cooled = Fraction(0)
        holes = dict.fromkeys(edges, Fraction(0))
        for matching in states:
            for size in range(n // 2 + 1):
                for marks in combinations(matching, size):
                    remaining = matching - set(marks)
                    probability = mass(remaining, weights) * mass(marks, bound) / divisor**size / total
                    if not marks:
                        real += probability
                        cooled += probability * multiplier**len(remaining - allowed)
                    elif size == 1:
                        holes[marks[0]] += probability * multiplier**len(remaining - allowed) / bound[marks[0]]
        assert real >= Fraction(1, 2) and cooled >= Fraction(1, 4)
        ratio, stepsizes = update_estimates(n, real, cooled, holes)
        current = sum(multiplier**((stage + 1) * len(m - allowed)) for m in states)
        assert ratio * prior == current
        prior = current
        following = {e: w * multiplier**int(e not in allowed) for e, w in weights.items()}
        norm = sum(mass(m, following) for m in states)
        balanced = {}
        for e in edges:
            direct = sum(mass(m, following) for m in perfect(vertices - set(e))) / norm
            assert direct == divisor * holes[e] / cooled
            balanced[e] = direct / prod(stepsizes[i] for i in e)
        for i in vertices:
            best = max(balanced[ordered(i, j)] for j in vertices - {i})
            assert Fraction(1, 4) <= best <= 1
        scales = [x * y for x, y in zip(scales, stepsizes, strict=True)]
    return steps


if __name__ == "__main__":
    local_moves()
    updates = 0
    edges = tuple(combinations(range(4), 2))
    for mask in range(64):
        allowed = {e for i, e in enumerate(edges) if mask >> i & 1}
        if any(m <= allowed for m in perfect(set(range(4)))):
            updates += marked_means(allowed, 4, 16)
    updates += marked_means(set(nx.circular_ladder_graph(3).edges()), 6, 26)
    assert annealed_count(nx.complete_graph(36), Fraction(1, 10), Fraction(1, 100),
                          Random(2)) == prod(range(1, 36, 2))
    print("exact marked updates, complete graph count", updates, prod(range(1, 36, 2)))
