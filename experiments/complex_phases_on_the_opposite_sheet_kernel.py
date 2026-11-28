"""Exact discrete angle counts and finite spectral controls for a sparse clause kernel."""
import cmath
from itertools import combinations, product
from math import pi, sin
from fractions import Fraction as F


def arc_checks(order):
    roots = [cmath.exp(2j * pi * i / order) for i in range(order)]
    directions = [cmath.exp(2j*pi*(i+0.25)/order) for i in range(order)]
    triples = 0
    for a, b in product(roots, repeat=2):
        signed = (roots[0], a, b)
        prob = sum(len({(z * w.conjugate()).real > 0 for z in signed}) == 1
                   for w in directions) / order
        best_residual = abs(abs(sum(signed)) - 1)
        assert best_residual + 1e-12 >= 2 * sin(pi * prob / 2) ** 2
        triples += 1
    return triples


def projection_checks():
    fano = [(j, (j+1) % 7, (j+3) % 7) for j in range(7)]
    assert len({tuple(sorted(pair)) for row in fano for pair in combinations(row, 2)}) == 21
    H = [[int(i in row) for i in range(7)] + [int(j == c) for j in range(7)]
         for c, row in enumerate(fano)]
    gram = [[sum(a*b for a,b in zip(x,y)) for y in H] for x in H]
    assert all(gram[i][j] == 1 + 3*(i == j) for i in range(7) for j in range(7))
    # The constant direction has eigenvalue 10; its orthogonal complement has 3.
    inverse = [[F(i == j, 3) - F(1,30) for j in range(7)] for i in range(7)]
    assert all(sum(gram[i][k]*inverse[k][j] for k in range(7)) == (i == j)
               for i in range(7) for j in range(7))
    for r in (1, 3, 6, 12):
        for value in (3, 10):
            ratio = 1 - F(value, 10)
            error = 1 - F(value, 10)*sum(ratio**j for j in range(r))
            assert 0 <= error == ratio**r <= F(9,10)**r
    best = 7
    for word in product((-1, 1), repeat=7):
        sums = [sum(word[i] for i in row) for row in fano]
        loss = sum(abs(t) == 3 for t in sums)
        assert sum((t - (1 if t > 0 else -1))**2 for t in sums) == 4*loss
        best = min(best, loss)
    assert best == 1


if __name__ == '__main__':
    count = sum(arc_checks(order) for order in (8, 16, 32, 64))
    projection_checks()
    print(f'{count} discrete relative phase triples, four projector radii, and all 128 Fano words passed.')
