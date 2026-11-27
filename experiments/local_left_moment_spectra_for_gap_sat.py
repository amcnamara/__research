"""Exact shared-threshold averaging with different feature spaces for each right site."""

from fractions import Fraction as F
from itertools import product
from math import asin, pi, sqrt
from random import Random


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def scale(vector, factor):
    return tuple(factor * x for x in vector)


def project(vector, axes):
    return tuple(sum(axis[j] * dot(axis, vector) for axis in axes) for j in range(len(vector)))


def run_case(rows, left, right, axes, rank, h, cap):
    # r=1 or 4 permits an exact rational normalization.
    root_rank = int(sqrt(rank))
    assert root_rank**2 == rank
    t = delta = gaussian_signal = 0
    for i, j, k, sign in rows:
        coordinates = [dot(axis, left[i]) for axis in axes[j]]
        t += sum(c * c for c in coordinates)
        gaussian_signal += sum(2 * c * asin(float(c)) / (pi * root_rank) for c in coordinates)
        pair = tuple(2 * x * y for x, y in zip(right[j], right[k]))
        delta += (1 - sign * dot(left[i], pair)) / 2
    t /= len(rows)
    delta /= len(rows)
    assert gaussian_signal / len(rows) + 1e-12 >= 2 * float(t) / (pi * root_rank)
    total, removed, thresholds = F(0), 0, 0
    for g in product((-1, 1), repeat=4):
        means = [max(F(-1), min(F(1), dot(g, l) / h)) for l in left]
        directions = []
        for basis in axes:
            v = project(g, basis)
            if dot(v, v) > cap**2 * rank:
                v = (0,) * 4
                removed += 1
            directions.append(scale(v, F(1, cap * root_rank)))
        scores = [F(0) for _ in left]
        for i, j, k, sign in rows:
            pair = tuple(2 * x * y for x, y in zip(right[j], right[k]))
            scores[i] += sign * dot(directions[j], pair) / len(rows)
        expected = dot(means, scores)
        endpoints = sorted({F(-1), F(1), *means})
        avg = F(0)
        for a, b in zip(endpoints, endpoints[1:]):
            prop = [1 if u >= (a + b) / 2 else -1 for u in means]
            avg += (b - a) * dot(prop, scores) / 2
            thresholds += 1
        assert avg == expected
        total += avg / 16
    bound = (float(t) - sqrt(3 * float(t)) * (1 / h + 1 / cap) - 2 * sqrt(float(delta))) / (h * cap * root_rank)
    assert float(total) + 1e-12 >= bound
    return removed, thresholds, bound > 0


def main():
    random = Random(1867)
    right = [tuple(F((-1) ** ((mask >> j) & 1), 2) for j in range(4)) for mask in range(16)]
    left_ids = [1, 2, 3, 4, 5, 7, 8]
    left = [right[i] for i in left_ids]
    basis = [right[i] for i in (0, 3, 5, 6)]
    assert all(dot(a, b) == int(a == b) for a, b in product(basis, repeat=2))
    removed = thresholds = positive = checks = 0
    for corrupted in (False, True):
        rows = []
        for i, mask in enumerate(left_ids):
            for j in random.sample(range(16), 4):
                k = j ^ mask
                sign = -1 if corrupted and j == 0 else 1
                rows.extend(((i, j, k, sign), (i, k, j, sign)))
        for rank in (1, 4):
            groups = [random.sample(basis, rank) for _ in right]
            for h, cap in ((1, 1), (2, 2), (8, 8)):
                a, b, c = run_case(rows, left, right, groups, rank, h, cap)
                removed += a
                thresholds += b
                positive += c
                checks += 1
    assert removed > 0 and positive > 0
    print(f"{checks} shared-direction controls, {thresholds} exact threshold intervals, "
          f"{removed} active projection cutoffs, {positive} strictly positive certified bounds")


if __name__ == "__main__":
    main()
