"""Exact tests of the spectral obstruction and its sign-dependent control."""

from fractions import Fraction as F
from itertools import product


def rejection(row):
    return int(row[0] == row[1] == row[2])


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def run():
    # K4,4 is 4-regular with normalized Laplacian gap one.
    n = 8
    edges = [(i, j) for i in range(4) for j in range(4, 8)]
    noise = F(1, 128)
    logical_weight = F(1, 12)
    private_weight = F(1, 48)
    assert n * logical_weight + len(edges) * private_weight == 1
    walsh = [tuple((-1) ** ((i & h).bit_count()) for i in range(n)) for h in range(n)]
    templates = [(0,), (1, 2), (1, 3, 5), (0, 1, 2, 3, 4)]
    tests = 0
    misses = 0
    for signs in product((-1, 1), repeat=n):
        parities = [signs[i] * signs[j] for i, j in edges]
        recovered = {0: 1}
        for (i, j), parity in zip(edges, parities, strict=True):
            if i in recovered:
                recovered[j] = recovered[i] * parity
            elif j in recovered:
                recovered[i] = recovered[j] * parity
        assert all(recovered[i] == signs[0] * signs[i] for i in range(n))
        private = tuple((-1) ** (i % 3) for i in range(len(edges)))
        paired_loss = F(0)
        for (i, j), p, y in zip(edges, parities, private, strict=True):
            a, b = signs[i], -p * signs[j]
            assert rejection((a, b, y)) == rejection((a, b, -y)) == 0
            # Mix the exact sign Gram with the identity. The actual
            # signed row predictions before averaging include the private pairs.
            for c in (y, -y):
                paired_loss += (1 + (1-noise) * (a*b + a*c + b*c)) / (8 * len(edges))
        assert paired_loss == noise / 4 <= F(1, 256)
        # In weighted coordinates multiply the sign word by sqrt(48).
        weighted = tuple(2 * z for z in signs) + private
        for modes in templates:
            # Orthogonal columns with private coordinates as well as logical ones.
            columns = [walsh[h] + walsh[h] * 2 for h in modes]
            rho = sum(F(dot(walsh[h], signs)**2, n*n) for h in modes)
            captured = sum(
                (1-noise) * F(dot(col, weighted)**2, 48 * dot(col, col))
                + noise * (n * logical_weight + len(edges) * private_weight) / dot(col, col)
                for col in columns
            )
            if rho <= F(1, 2):
                assert 1 - captured > F(1, 6)
                misses += 1
            tests += 1
    assert misses > 0
    # The source compiler after reference synchronization, with a common zero bit.
    for a, b, c in product((False, True), repeat=3):
        minimum = min(rejection((a, b, aux)) + rejection((not aux, c, False))
                      for aux in (False, True))
        assert minimum == int(not (a or b or c))
    print(f"256 gauges, {tests} template tests, {misses} certified misses, "
          "8 residual source truth-table entries.")


if __name__ == "__main__":
    run()
