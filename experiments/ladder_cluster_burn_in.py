"""Exact Swendsen-Wang densities, midpoint bounds and pinned transfer on a ladder."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod

from ladder_relative_orientations import ladder_edges, ladder_partition


def column(word, j, length):
    return ((word >> j) & 1) + 2 * ((word >> (length + j)) & 1)


def agreements(left, right):
    # Rung of left, top rail, bottom rail during one column step.
    return int(left in (0, 3)) + 2 * int((left ^ right) & 1 == 0) + 4 * int((left ^ right) & 2 == 0)


@cache
def layer_step(t, partition, old_agree, new_agree, closing):
    # Boundary positions 0,1 are the first column; 2,3 are the departing column.
    next_top, next_bottom = (0, 1) if closing else (4, 5)
    edges = ((2, 3), (2, next_top), (3, next_bottom))
    eligible = old_agree & new_agree
    result = defaultdict(Fraction)
    bonds = eligible
    while True:
        labels = list(partition) if closing else [*partition, 4, 5]
        for e, (i, j) in enumerate(edges):
            if bonds & (1 << e):
                left, right = labels[i], labels[j]
                labels = [left if v == right else v for v in labels]
        kept = [] if closing else [labels[i] for i in (0, 1, 4, 5)]
        closed = len(set(labels) - set(kept))
        ids = {v: i for i, v in enumerate(dict.fromkeys(kept))}
        new_partition = tuple(ids[v] for v in kept)
        count = bonds.bit_count()
        result[new_partition] += (1-t)**count * t**(old_agree.bit_count()-count) / (1 << closed)
        if not bonds:
            break
        bonds = (bonds - 1) & eligible
    return tuple(result.items())


def history_density(length, t, start, end, sweeps):
    """Sum over all intermediate spins and bonds in k times exp(O(sweeps)) work."""
    if length < 3 or sweeps < 1:
        raise ValueError("Use at least three rungs and one complete sweep.")

    def choices(j):
        return [(column(start, j, length), *middle, column(end, j, length))
                for middle in product(range(4), repeat=sweeps-1)]

    probability = 0
    for first in choices(0):
        table = {(first, ((0, 1, 0, 1),) * sweeps): Fraction(1)}
        for j in range(1, length+1):
            closing = j == length
            possible = [first] if closing else choices(j)
            updated = defaultdict(Fraction)
            for (old, partitions), mass in table.items():
                for new in possible:
                    same = [agreements(a, b) for a, b in zip(old, new)]
                    layers = [layer_step(t, p, same[i], same[i+1], closing)
                              for i, p in enumerate(partitions)]
                    for outcomes in product(*layers):
                        key = (new, tuple(p for p, _ in outcomes))
                        updated[key] += mass * prod(weight for _, weight in outcomes)
            table = updated
        probability += sum(table.values())
    return probability


def direct_kernel(length, t):
    # Common integer denominator for a full row. Count compatible colorings of
    # the retained bonds directly, independently of the column partitions.
    edges = ladder_edges(length)
    size = 1 << (2*length)
    edge_count = len(edges)
    all_edges = (1 << edge_count) - 1
    a, b = t.as_integer_ratio()
    masks = [sum(1 << i for i, (u, v) in enumerate(edges) if ((x >> u) ^ (x >> v)) & 1 == 0)
             for x in range(size)]
    compatible = [[x for x, mask in enumerate(masks) if mask & bonds == bonds]
                  for bonds in range(1 << edge_count)]
    denominator = b**edge_count * size
    rows = []
    for mask in masks:
        row = [0] * size
        bonds = mask
        while True:
            count = bonds.bit_count()
            numer = (b-a)**count * a**(mask.bit_count()-count) * b**(all_edges ^ mask).bit_count()
            numer *= size // len(compatible[bonds])
            for y in compatible[bonds]:
                row[y] += numer
            if not bonds:
                break
            bonds = (bonds - 1) & mask
        assert sum(row) == denominator
        rows.append(row)
    weights = [a**(all_edges ^ mask).bit_count() * b**mask.bit_count() for mask in masks]
    assert Fraction(sum(weights), b**edge_count) == ladder_partition(length, t, t)
    assert all(weights[x]*rows[x][y] == weights[y]*rows[y][x]
               for x in range(size) for y in range(size))
    return rows, denominator, weights


def multiply(left, right):
    columns = list(zip(*right))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in left]


def check_kernel():
    k, t = 3, Fraction(1, 3)
    rows, denominator, weights = direct_kernel(k, t)
    total = sum(weights)
    square = multiply(rows, rows)
    endpoints = [(0, y) for y in range(len(rows))]
    endpoints.extend([(13, 9), (23, 34), (48, 0)])
    for x, y in endpoints:
        assert history_density(k, t, x, y, 1) == Fraction(rows[x][y], denominator)
    two_step = [(0, y) for y in (0, 1, 7, 17, 27, 42, 63)] + [(13, 9), (23, 34)]
    for x, y in two_step:
        assert history_density(k, t, x, y, 2) == Fraction(square[x][y], denominator**2)

    current, normalizer = rows, denominator
    for half_time in range(1, 15):
        distance = max(sum(abs(p*total - w*normalizer) for p, w in zip(row, weights))
                       for row in current)
        if 2 * distance <= total * normalizer:
            break
        current = multiply(current, rows)
        normalizer *= denominator
    else:
        raise AssertionError("The finite chain did not reach the TV threshold.")
    doubled = multiply(current, current)
    for row in doubled:
        assert all(2*p*total >= w*normalizer**2 for p, w in zip(row, weights))
    moment = sum(Fraction(w*w*normalizer**2, p*total**2) for p, w in zip(doubled[0], weights))
    assert 1 <= moment <= 2
    large, denom_large, _ = direct_kernel(4, t)
    for x, y in ((0, 0), (0, 105), (65, 122), (255, 90)):
        assert history_density(4, t, x, y, 1) == Fraction(large[x][y], denom_large)
        expected = sum(a * large[z][y] for z, a in enumerate(large[x]))
        assert history_density(4, t, x, y, 2) == Fraction(expected, denom_large**2)
    cube_entry = sum(p * rows[z][42] for z, p in enumerate(square[0]))
    assert history_density(k, t, 0, 42, 3) == Fraction(cube_entry, denominator**3)
    return len(endpoints)+4, len(two_step)+4, half_time, moment


def interval_marginals(t, allowed, left, right):
    # Exact forward and backward weights on a cut cycle with two supplied ends.
    a, b = t.as_integer_ratio()
    rail = [[a**(x^y).bit_count() * b**(2-(x^y).bit_count()) for y in range(4)] for x in range(4)]
    unary = [[(a if v in (1, 2) else b) * int(v in values) for v in range(4)] for values in allowed]
    forward = [[int(v == left) for v in range(4)]]
    for weight in unary:
        forward.append([weight[v] * sum(forward[-1][u]*rail[u][v] for u in range(4)) for v in range(4)])
    future = [rail[v][right] for v in range(4)]
    marginals = []
    for j in reversed(range(len(unary))):
        masses = [forward[j+1][v] * future[v] for v in range(4)]
        marginals.append([Fraction(mass, sum(masses)) for mass in masses])
        future = [sum(rail[u][v]*unary[j][v]*future[v] for v in range(4)) for u in range(4)]
    return marginals[::-1]


def check_pins():
    cases = nontrivial = 0
    for k, t in product((7, 16, 33), (Fraction(1, 3), Fraction(3, 4))):
        alpha = 1-t*t
        for pattern in ([(0, 1, 2, 3)], [(0, 1, 2, 3), (0, 2), (0, 1, 2, 3), (2, 3)]):
            allowed = [pattern[j % len(pattern)] for j in range(1, k)]
            marginals = {(a, b): interval_marginals(t, allowed, a, b) for a, b in product(range(4), repeat=2)}
            for a, b in combinations(range(4), 2):
                for right, slack in ((a, False), (b, True)):
                    for j, (p, q) in enumerate(zip(marginals[a, a], marginals[b, right]), start=1):
                        bound = alpha**j + (alpha**(k-j) if slack else 0)
                        distance = sum(abs(x-y) for x, y in zip(p, q)) / 2
                        assert distance <= bound
                        nontrivial += bound < 1
                        cases += 1
    return cases, nontrivial


if __name__ == "__main__":
    one, two, half, moment = check_kernel()
    print(f"Compared {one} one-sweep, {two} two-sweep and one three-sweep density with direct bond enumeration.")
    print(f"Three rungs, odds 1/3: TV <= 1/4 after {half} sweeps from every word.")
    print(f"At twice that time all 4096 ratios are at least 1/2; the zero-start moment is {float(moment):.8f}.")
    pins, nontrivial = check_pins()
    print(f"Verified {pins} pinned transfer comparisons, including {nontrivial} with a bound below one.")
