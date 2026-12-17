"""Conditional square costs before and after a name-cycle projection."""

from collections import Counter, defaultdict
from itertools import pairwise

from testing_a_signed_determinant_at_the_true_address import (
    bit,
    coeff,
    det,
    encode,
    family,
    force,
    parity,
    rows,
    tours,
)


def fibers(H):
    X = encode(H, 1)
    G = [encode(H, x) for x in range(1 << len(tours(H)))]
    spectrum = coeff(rows(H))
    by_coset = defaultdict(dict)
    for i, d in spectrum.items():
        j = min(range(len(G)), key=lambda x: i ^ G[x])
        by_coset[i ^ G[j]][j] = d
    assert by_coset[0] == {1: spectrum[X]}
    powers = []
    for p in range(len(G)):
        powers.append(
            sum(
                sum((1 - 2 * parity(x & p)) * d for x, d in cell.items()) ** 2
                for cell in by_coset.values()
            )
        )
    assert sum(powers) == len(spectrum) * len(G)
    assert min(powers) >= sum(len(cell) == 1 for cell in by_coset.values())
    print("cosets", Counter(map(len, by_coset.values())), "conditional squares", powers)
    return powers


def mixed(H):
    # A determinant-one shear across occurrences in every nonsingleton
    # name on each choice. Proper row powers need not be tree indicators.
    M = rows(H)
    for W in tours(H).values():
        if len(W) > 1:
            for b in range(2):
                for i, j in pairwise(W):
                    M[i][b][:] = [x + y for x, y in zip(M[i][b], M[j][b])]
    return M


def coefficients(M):
    # A rational leading echelon test rejects dependent partial choices.
    # Only for the small switched check, using exact integer determinants.
    def extend(i, basis, a, mask):
        if i == len(M):
            yield mask, det(a)
            return
        for b, row in enumerate(M[i]):
            v = list(row)
            for pivot, t in basis:
                if v[pivot]:
                    v = [t[pivot] * y - v[pivot] * x for x, y in zip(t, v)]
            if any(v):
                j = next(j for j, x in enumerate(v) if x)
                yield from extend(i + 1, basis + [(j, v)], a + [row], mask | (b << i))

    return dict(extend(0, [], [], 0))


def residual():
    # The mixed check uses two
    # triples and every pin set, including contracting to binary rows.
    H = [(1, 2, 3), (-1, 3, 4)]
    X = 4
    M = mixed(H)
    C = coefficients(M)
    assert abs(C[encode(H, X)]) == 1
    for x in range(16):
        good = all(any(bit(x, t) for t in row) for row in H)
        assert abs(C.get(encode(H, x), 0)) == int(good)
    prices = {}
    for J in range(16):
        fixed = encode(H, J)
        cost = sum(d * d for w, d in C.items() if not ((w ^ encode(H, X)) & fixed))
        closed = J
        while True:
            before = closed
            for c in H:
                rest = [t for t in c if not bit(closed, abs(t))]
                if len(rest) == 1 and not any(bit(X, t) for t in c if t not in rest):
                    assert bit(X, rest[0])
                    closed |= 1 << (abs(rest[0]) - 1)
            if before == closed:
                break
        m = sum(all(not bit(closed, abs(t)) for t in c) for c in H)
        assert cost >= (1 if closed == 15 else 2 ** (m + 1))
        prices[J] = cost
    print("mixed", prices)


if __name__ == "__main__":
    assert fibers(force((1, 2, 3), 1)) == [1018, 826, 814, 1006, 814, 1006, 1018, 826]
    p = fibers(family(1))
    assert min(p) == 3860 and max(p) == 7312
    residual()
