"""Check the guarded pair-type histogram and local thermal leaf law."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from contextual_plane_relaxation import (
    BITS3, compiled_rows, observable, scale, square_contexts,
)


def pair(a, b):
    return tuple(sorted((a, b)))


def ordinary_histogram(old, contexts, weight):
    hist = Counter()
    for _, parity, _, projectors in contexts:
        for forbidden in BITS3:
            if sum(forbidden) % 2 == parity:
                continue
            rows = [compiled_rows((*old, *(x ^ y for x, y in zip(w, forbidden)))) for w in BITS3]
            for index in range(8):
                matrices = [observable(projectors, [t[index][i] for t in rows]) for i in range(3)]
                opposite = [scale(-1, matrix) for matrix in matrices]
                for i, j in combinations(range(3), 2):
                    hist[pair(matrices[i], matrices[j])] += 1
                    hist[pair(opposite[i], opposite[j])] += 1
                for matrix, neg in zip(matrices, opposite):
                    hist[pair(matrix, neg)] += weight
    return hist


def balanced_hist(scaffold, tables):
    sizes = Counter()
    n = 1 + max(i for scope, _ in scaffold for i in scope)
    width = (n - 1).bit_length()
    for mask in range(1 << (width + 1)):
        for scope, signs in scaffold:
            gauged = tuple(bit ^ ((mask & ((1 << width) | i)).bit_count() % 2)
                           for i, bit in zip(scope, signs))
            sizes[gauged] += 1
    assert len(set(sizes.values())) == 1 and len(sizes) == 8
    total = Counter()
    for old, count in sizes.items():
        # Complementary guarded clauses in each of the three cyclic rotations.
        for k in range(3):
            rotated = old[k:] + old[:k]
            for tup in (rotated, tuple(1 - s for s in rotated)):
                for key, multiplicity in tables[tup].items():
                    total[key] += count * multiplicity
    size = total.total()
    return {key: Fraction(value, size) for key, value in total.items()}


def leaf_controls():
    tested = 0
    for a, b in product((-1, 1), repeat=2):
        endpoints = Counter()
        leaf_law = Counter()
        for fair, choice in product((-1, 1), (0, 1)):
            x, y = fair * a, fair * b
            leaf = -((x, y)[choice])
            endpoints[x, y, leaf] += 1
            leaf_law[leaf] += 1
        for x, y, leaf in endpoints:
            assert len({x, y, leaf}) == 2
            legal = [z for z in (-1, 1) if len({x, y, z}) == 2]
            assert len({endpoints[x, y, z] for z in legal}) == 1
        assert leaf_law[-1] == leaf_law[1] == 2
        tested += 4
    return tested


if __name__ == '__main__':
    # W=4 is sufficient for the bookkeeping identities on the port tables.
    # In the theorem W must also be divisible by every source occurrence degree.
    W = 4
    contexts = square_contexts()
    tables = {x: ordinary_histogram(x, contexts, W) for x in BITS3}
    reference = balanced_hist([((0, 1, 2), (0, 0, 0))], tables)
    other = balanced_hist([((0, 1, 3), (1, 0, 0)), ((1, 2, 4), (0, 0, 0)),
                           ((0, 3, 4), (1, 1, 0)), ((0, 2, 3), (0, 1, 0))], tables)
    assert reference == other
    # Matrices returned by observable() are scaled by 8 on four real dimensions.
    mean = sum(prob * Fraction(256 - sum(x*y for x,y in zip(a,b)), 512)
               for (a,b), prob in reference.items())
    assert mean == Fraction(3 * W + 4, 3 * (W + 2))
    print(f'{len(tables)} guarded tables, {len(reference)} identical pair types on two scaffolds; '
          f'mean {mean}; {leaf_controls()} shared-sign leaf rows')
