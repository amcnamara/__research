"""Rational four-state control for the raw shell ground-state inequality."""

from fractions import Fraction as F
from itertools import product


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def apply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def parent(psi):
    # Each summand is the orthogonal projector onto the vector perpendicular
    # to the ground amplitudes on one of the three adjacent pairs.
    h = [[F(0) for _ in psi] for _ in psi]
    for i in range(len(psi) - 1):
        norm = psi[i] ** 2 + psi[i + 1] ** 2
        v = [0] * len(psi)
        v[i], v[i + 1] = psi[i + 1], -psi[i]
        for j in (i, i + 1):
            for k in (i, i + 1):
                h[j][k] += F(v[j] * v[k], norm)
    return h


def check_scale(a):
    d = F(1, 1 + a * a)
    positive = (a, 1, 1, a)
    h0 = parent(positive)
    odd_columns = [apply(h0, v) for v in ((1, 0, 0, -1), (0, 1, -1, 0))]
    even_columns = [apply(h0, v) for v in ((1, 0, 0, 1), (0, 1, 1, 0))]
    for columns, parity in ((odd_columns, -1), (even_columns, 1)):
        assert all(column == [parity * x for x in reversed(column)]
                   for column in columns)
    assert even_columns[0][0] + even_columns[1][1] == 1
    assert even_columns[0][0] * even_columns[1][1] == even_columns[0][1] * even_columns[1][0]
    assert odd_columns[0][0] + odd_columns[1][1] == 2
    det = odd_columns[0][0] * odd_columns[1][1] - odd_columns[0][1] * odd_columns[1][0]
    assert det == d
    # The odd characteristic polynomial is positive at d/2 and negative at d.
    # Its smaller root is the gap, below the even excited energy 1.
    assert (d / 2) ** 2 - 2 * (d / 2) + d > 0 > d * d - 2 * d + d
    for signs in product((-1, 1), repeat=4):
        psi = tuple(s * x for s, x in zip(signs, positive))
        h = parent(psi)
        assert all(h[i][j] == signs[i] * signs[j] * h0[i][j]
                   for i in range(4) for j in range(4))
        assert not any(apply(h, psi))
        left = (psi[0], psi[1], 0, 0)
        right = (0, 0, psi[2], psi[3])
        norm = dot(psi, psi)
        qa, qe = F(dot(left, left), norm), F(psi[1] ** 2 + psi[2] ** 2, norm)
        assert qa == F(1, 2) and qe == d
        test = tuple(l - qa * x for l, x in zip(left, psi))
        numerator = dot(test, apply(h, test))
        assert dot(test, psi) == 0 and dot(test, test) == norm * qa * (1 - qa)
        assert numerator == -dot(left, apply(h, right))
        assert numerator / dot(test, test) == d
        # ||H|| < 2 by the even/odd spectra. This numerically fixes the factor 2.
        assert d <= 2 * qe / (2 * qa * (1 - qa))


if __name__ == "__main__":
    for power in range(13):
        check_scale(2 ** power)
    print("208 sign patterns across 13 shell scales passed the exact cut and spectral checks.")
