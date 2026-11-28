"""Exact signed-NAE control without giving the decoder the cloud partition."""

from fractions import Fraction
from itertools import product
from random import Random

from reading_interior_minority_modes_of_native_clauses import adjacency, loss, nullspace_rows


def rows_for_layers(layers):
    def site(i, a, t):
        return 15 * (t % layers) + 3 * (i % 5) + a

    rows = []
    for t, i in product(range(layers), range(5)):
        for labels in product(range(3), repeat=3):
            rows.append(tuple((site(i + k, a, t), 1) for k, a in enumerate(labels)))
        for a in range(3):
            rows.append(((site(i, a, t), 1), (site(i, a, t + 1), 1),
                         (site(i, a, t + 2), -1)))
    return rows


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def orthogonal_columns(rows):
    basis = []
    for column in zip(*rows, strict=True):
        v = list(map(Fraction, column))
        for q in basis:
            weight = dot(v, q) / dot(q, q)
            v = [x - weight * y for x, y in zip(v, q, strict=True)]
        assert any(v)
        basis.append(v)
    return basis


def sign_in_quadratic_field(a, b):
    """Sign of a+b*sqrt(5); settle the ambiguous case by exact squaring."""
    if b < 0:
        return -sign_in_quadratic_field(-a, -b)
    if a >= 0:
        return int(a > 0 or b > 0)
    difference = 5 * b * b - a * a
    return (difference > 0) - (difference < 0)


def projector_words(matrix):
    # The ground eigenvalue and its conjugate are roots of t^2+31t+139.
    size = len(matrix)
    quadratic = [[dot(row, col) + 31 * row[j] + 139 * (i == j)
                  for j, col in enumerate(matrix)] for i, row in enumerate(matrix)]
    basis = orthogonal_columns(nullspace_rows(quadratic))
    assert len(basis) == 4
    norms = [dot(q, q) for q in basis]
    for j in range(size):
        # Project e_j onto both conjugate eigenspaces, then annihilate
        # the higher one with its eigenvalue (-31+9 sqrt(5))/2.
        col = [sum(q[j] * q[i] / norm for q, norm in zip(basis, norms, strict=True))
               for i in range(size)]
        acol = [dot(row, col) for row in matrix]
        rational = [-31*x - 2*y for x, y in zip(col, acol, strict=True)]
        radical = [9 * x for x in col]
        # Check 2 A v=(-31-9 sqrt(5))v coefficient by coefficient.
        assert all(2 * dot(row, rational) == -31 * a - 45 * b
                   and 2 * dot(row, radical) == -31 * b - 9 * a
                   for row, a, b in zip(matrix, rational, radical, strict=True))
        word = [sign_in_quadratic_field(a, b) for a, b in zip(rational, radical, strict=True)]
        assert all(word)
        yield word


def main():
    pentagon = [tuple(((i+k) % 5, 1) for k in range(3)) for i in range(5)]
    passing = 0
    for word in product((-1, 1), repeat=5):
        if loss(pentagon, word):
            continue
        counts = [0] * 5
        for row in pentagon:
            for site, _ in row:
                if sum(word[site] == word[j] for j, _ in row) == 1:
                    counts[site] += 1
        assert sum(counts) == 5 and len(set(counts)) > 1
        passing += 1
    assert passing > 0

    layers = 5
    size = 15 * layers
    rows = rows_for_layers(layers)
    assert len(rows) == 10 * size
    assert len({tuple(sorted(i for i, _ in row)) for row in rows}) == len(rows)
    assert all(sum(i == j for row in rows for i, _ in row) == 30 for j in range(size))
    rng = Random(2811)
    relabel = list(range(size))
    rng.shuffle(relabel)
    switches = rng.choices((-1, 1), k=size)
    rows = [tuple((relabel[i], s * switches[i]) for i, s in row) for row in rows]
    matrix = adjacency(rows, size)
    for word in projector_words(matrix):
        assert loss(rows, word) == 0
        assert sum(word[i] * dot(matrix[i], word) for i in range(size)) == -2 * len(rows)
    print(f"{passing} perfect five-cycle words all have varying minority counts. "
          f"All {size} projector columns give zero loss on {len(rows)} switched rows.")


if __name__ == "__main__":
    main()
