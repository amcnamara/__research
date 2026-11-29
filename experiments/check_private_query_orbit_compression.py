"""Rational stabilizer tests for a finite private-label query dual."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod
from random import Random


@cache
def compositions(total, parts):
    if parts == 1:
        return ((total,),)
    return tuple((first, *tail) for first in range(total + 1)
                 for tail in compositions(total - first, parts - 1))


def orbit_size(counts):
    available = sum(counts)
    size = 1
    for count in counts:
        size *= comb(available, count)
        available -= count
    return size


def char(mask, y):
    return (-1) ** ((mask & y).bit_count() % 2)


@cache
def character_sum(mask_type, raw_type):
    """The raw point value of the *sum* of Walsh masks of the requested type."""
    if not any(raw_type):
        return 1
    raw = next(y for y, count in enumerate(raw_type) if count)
    tail_raw = tuple(count - (i == raw) for i, count in enumerate(raw_type))
    result = 0
    for mask, count in enumerate(mask_type):
        if count:
            tail_mask = tuple(v - (i == mask) for i, v in enumerate(mask_type))
            result += char(mask, raw) * character_sum(tail_mask, tail_raw)
    return result


def psd(matrix):
    """Exact Schur test, including a zero pivot with a nonzero off-diagonal."""
    matrix = [[F(entry) for entry in row] for row in matrix]
    for i in range(len(matrix)):
        pivot = matrix[i][i]
        if pivot < 0:
            return False
        if not pivot:
            if any(matrix[i][i+1:]):
                return False
            continue
        for j in range(i+1, len(matrix)):
            if matrix[i][j]:
                ratio = matrix[i][j] / pivot
                for h in range(j, len(matrix)):
                    matrix[j][h] -= ratio * matrix[i][h]
    return True


def all_types(sizes, alphabet, cap=None):
    types = product(*(compositions(size, alphabet) for size in sizes))
    return [v for v in types if cap is None or sum(sum(cell[1:]) for cell in v) <= cap]


def full_matrix(labels, alphabet, cap, weights):
    masks = [m for m in product(range(alphabet), repeat=len(labels)) if sum(v != 0 for v in m) <= cap]
    diagonal = []
    for y in product(range(alphabet), repeat=len(labels)):
        key = tuple(tuple(sum(labels[i] == a and y[i] == b for i in range(len(labels)))
                          for b in range(alphabet)) for a in sorted(set(labels)))
        diagonal.append((y, weights[key]))
    @cache
    def coefficient(m):
        return sum(weight * prod(char(a, b) for a, b in zip(m, y)) for y, weight in diagonal)
    scale = alphabet**len(labels)
    return [[scale * int(a == b) - coefficient(tuple(x ^ y for x, y in zip(a, b)))
             for b in masks] for a in masks]


def stabilizer_matrices(sizes, alphabet, cap, weights, *, constant_test_only=False):
    n = sum(sizes)
    for reference in all_types(sizes, alphabet, cap):
        if constant_test_only and any(any(cell[1:]) for cell in reference):
            continue
        cells = [(label, count) for label, mask_type in enumerate(reference) for count in mask_type if count]
        cell_sizes = tuple(count for _, count in cells)
        masks = all_types(cell_sizes, alphabet, cap)
        matrix = [[(alphabet**n * prod(orbit_size(v) for v in p)) if p == p2 else 0
                   for p2 in masks] for p in masks]
        for y in all_types(cell_sizes, alphabet):
            key = tuple(tuple(sum(v[raw] for v, (a, _) in zip(y, cells) if a == label)
                              for raw in range(alphabet)) for label in range(len(sizes)))
            weight = weights[key] * prod(orbit_size(v) for v in y)
            col = [prod(character_sum(m, v) for m, v in zip(p, y)) for p in masks]
            for i, ki in enumerate(col):
                if ki:
                    for j in range(i, len(masks)):
                        matrix[i][j] -= weight * ki * col[j]
        yield matrix


def run():
    rng = Random(29111)
    counts = Counter()
    for sizes, alphabet, cap in [((2,), 8, 1), ((1, 1), 8, 1), ((3,), 4, 1),
                                 ((3,), 2, 2), ((2, 2), 2, 1), ((5,), 2, 2),
                                 ((2,), 4, 0), ((2,), 4, 2)]:
        labels = [a for a, size in enumerate(sizes) for _ in range(size)]
        full_types = all_types(sizes, alphabet)
        for trial in range(12):
            if trial == 0:
                weights = dict.fromkeys(full_types, 1)
            elif trial == 1:
                weights = dict.fromkeys(full_types, F(3, 4))
            else:
                denom = rng.choice([3, 4, 5, 8])
                weights = {key: F(rng.randrange(10), denom)**2 for key in full_types}
            expected = psd(full_matrix(labels, alphabet, cap, weights))
            reduced = [psd(matrix) for matrix in stabilizer_matrices(sizes, alphabet, cap, weights)]
            assert expected == all(reduced)
            counts["full matrices"] += 1
            counts["stabilizer tests"] += len(reduced)
            counts["feasible instances"] += expected

    # With one label and n=2, an antisymmetric degree-one amplitude supported
    # on opposite low bits detects the violation missed by symmetric amplitudes.
    for alphabet in (2, 8):
        weights = {key: F(36 if sum(key[0][1::2]) == 1 else 1, 25)
                   for key in all_types((2,), alphabet)}
        assert all(psd(m) for m in stabilizer_matrices((2,), alphabet, 1, weights, constant_test_only=True))
        assert not psd(full_matrix([0, 0], alphabet, 1, weights))
        assert not all(psd(m) for m in stabilizer_matrices((2,), alphabet, 1, weights))
        counts["symmetric-only counterexamples"] += 1
    return dict(counts)


if __name__ == "__main__":
    print(run())
