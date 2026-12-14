"""Count full Cartesian products of field words and audit the three scalar columns.

The only call into the published encoder is for its public check rows.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil

import numpy as np
from checking_conjugate_columns_of_the_public_demand_array import orbit


def rows(width):
    m = {500: 2, 32600: 7}[width]
    polys, log = orbit(256, range(m + 1))
    order = sorted(range(len(polys)), key=polys.__getitem__)[:width]
    G = log[:m, order]
    s = log[m, order]
    parts = np.array([0 if x % 3 != 2 else {0: 1, 4: 3}.get(x % 5, 2) for x in s])
    return G, parts


def build(G, parts, h3, h5, H, removed=None, omit=None):
    # One original digit per prime, then scalar, messages, and free digits.
    R = list(np.flatnonzero(parts == 3))
    digits = {q: 3 - h - H for q, h in [(3, h3), (5, h5)]}
    cols = {}
    for q, number in digits.items():
        M = np.zeros((4 + number, 500), dtype=np.int64)
        M[0, parts == 0] = 1
        M[1, parts == (1 if q == 3 else 2)] = 1
        M[2:4, :] = G
        cols[q] = M
    cursor = 0
    for q, num in digits.items():
        for j in range(num):
            for k in range(1, q):
                col = R[cursor]
                cursor += 1
                cols[q][1, col] = 1
                if removed != (q, j, k):
                    cols[q][4 + j, col] = k
    for c in R[cursor:]:
        cols[3][1, c] = 1
    if H:
        for idx, (a, b) in enumerate([((0, 0), (-1, 1)), ((0, 0), (-2, 1)), ((-1, 1), (1, 0))]):
            if idx != omit:
                cols[3][:2, R[-3 + idx]] = a
                cols[5][:2, R[-3 + idx]] = b
    return cols


def zero_columns(q, G, H, old):
    choices = [range(q) if old is None else [old], range(q) if H else [1]] + [range(q)] * (
        len(G) - 2
    )
    X = np.array(list(product(*choices)))
    assert len(X) == q**5
    words = (X @ G) % q
    assert len({x.tobytes() for x in words}) == len(X)
    zeros = [
        int.from_bytes(z, "little") for z in np.packbits(words == 0, axis=1, bitorder="little")
    ]
    return [(int(x), z) for x, z in zip(X[:, 0], zeros)]


def count(G, p, H, u, v, removed=None, omit=None):
    M = build(G, p, u is None, v is None, H, removed, omit)
    A, B = [zero_columns(q, M[q], H, x) for q, x in ((3, u), (5, v))]
    return Counter((x, y) for x, s in A for y, t in B if not s & t)


def rank(matrix, q):
    # Direct Gaussian elimination, starting from the least populated columns.
    L = matrix.copy() % q
    r = 0
    for j in np.argsort(np.count_nonzero(L, axis=0)):
        nz = r + np.flatnonzero(L[r:, j])
        if len(nz) == 0:
            continue
        L[[r, nz[0]]] = L[[nz[0], r]]
        pivot = L[r] * pow(int(L[r, j]), -1, q) % q
        if len(nz) > 1:
            z = nz[1:]
            L[z] = (L[z] - L[z, j, None] * pivot) % q
        r += 1
    return r


def verify_system(G, p, H, u, v):
    # Read just the published equations, never their encoder or inverse.
    from a_unique_cover_after_deterministic_expansion import Unique, pilot

    old = {q: ([] if z is None else [[1]]) for q, z in ((3, u), (5, v))}
    solver = Unique(*pilot(500), old, 1, homogeneous=bool(H))
    M = build(G, p, u is None, v is None, H)
    for q, z in ((3, u), (5, v)):
        rows = list(solver.checks(q, [] if z is None else [z]))
        A = np.zeros((len(rows), 500), dtype=np.int64)
        rhs = []
        for j, (r, b) in enumerate(rows):
            for col, value in r.items():
                A[j, col] = value
            rhs.append(b)
        assert len(A) == 495 and rank(A, q) == 495
        C = A @ M[q].T % q
        free = [i for i in range(len(M[q])) if i >= 2 or (i == 0 and z is None) or (i == 1 and H)]
        assert len(free) == 5 and rank(M[q][free], q) == 5
        assert not C[:, free].any()
        assert not ((C[:, 0] * (z or 0) + C[:, 1] * (1 - H) - rhs) % q).any()


def scalars():
    pairs = list(product(range(3), range(5)))[1:]
    values = list(product([1, 2], [1, 2, 3, 4]))

    def forms(q):
        return [(1, 0)] + [(r, 1) for r in range(q)] + [(0, 0)]

    tests = list(product(forms(3), forms(5)))
    errors = []
    for (a, b), (c, d) in tests:
        errors.append(
            [
                sum(
                    (1 << j)
                    for j, (s, t) in enumerate(values)
                    if (a * x + b * s) % 3 == 0 and (c * y + d * t) % 5 == 0
                )
                for x, y in pairs
            ]
        )
    hits = []
    for k in range(4):
        ok = []
        for pick in combinations(range(len(tests)), k):
            for j in range(len(pairs)):
                lost = 0
                for i in pick:
                    lost |= errors[i][j]
                if lost.bit_count() != 4:
                    break
            else:
                ok.append(pick)
        hits.append(ok)
    assert list(map(len, hits)) == [0, 0, 0, 24]
    form = Counter()
    for triple in hits[-1]:
        Ts = [tests[i] for i in triple]
        form[sum(b == 0 and a == 0 for (a, b), _ in Ts)] += 1
    assert form == {2: 12, 0: 12}
    print("minimal homogeneous triples", form)
    # Without any ternary-only cover, positive quinary nullity need not cost four.
    # Ternary arm identically zero. Quinary projection (y,v) -> y.
    for y in range(5):
        assert [v for v in range(5) if all((y + i * v) % 5 for i in range(5))] == ([0] if y else [])


def margins():
    expected = {256: [261, 51, 102], 1 << 20: [3053869830, 763222790, 1373842965]}
    for Q, m in [(256, 7), (2**20, 2**15)]:
        B = Q * (Q - 1) // 2
        assert (Q - 1) % 15 == 0
        bounds = []
        for d, L, r in [(F(2, 3), F(4, 3), 15), (F(1, 15), 1, 3), (F(1, 5), F(3, 2), 5)]:
            bounds.append(ceil(B * (d - (r - 1) * ((m + 1) * L - d) / Q) / r))
        assert bounds == expected[Q]
        if Q == 256:
            G, p = rows(32600)
            moved = (G % 3 == 0).all(axis=0)
            assert sum(moved) == 35 and not (G % 5 == 0).all(axis=0).any()
            assert list(np.bincount(p[moved])) == [32, 1, 1, 1]
            left = np.bincount(p[~moved], minlength=4)
            assert sum(moved) + left[3] == 2207
            cost = np.array([10, 1, 3]) * (B // 15) - left[:3]
            assert list(cost) == [60, 3, 8]
            assert list(bounds - cost) == [201, 48, 94]
            print("Q=256 loss and guaranteed remaining counts", cost, bounds - cost)
        else:
            print("Q=2^20 guaranteed counts", bounds)


def run():
    G, p = rows(500)
    assert np.array_equal(np.bincount(p), [328, 37, 97, 38])
    for H in (0, 1):
        scenarios = [(None, None), (0, None), (None, 0), (0, 0)]
        if not H:
            scenarios.extend([(1, None), (None, 4), (2, 3)])
        for u, v in scenarios:
            verify_system(G, p, H, u, v)
            baseline = count(G, p, H, u, v)
            print("hom", H, "old pins", u, v, Counter(baseline.values()))
            assert baseline == Counter(
                {
                    (x, y): 1 + 3 * H
                    for x in range(3)
                    for y in range(5)
                    if (u is None or x == u) and (v is None or y == v) and (x or y)
                }
            )
            for q, k in ((3, 1), (5, 4)):
                assert count(G, p, H, u, v, removed=(q, 0, k)) == Counter(
                    {x: 2 * c for x, c in baseline.items()}
                )
    for j in range(3):
        a = count(G, p, 1, None, None, omit=j)
        expected = {
            (x, y): 4 + (2 if j < 2 and y else 4 if j == 2 and not y else 0)
            for x in range(3)
            for y in range(5)
            if x or y
        }
        assert a == Counter(expected)
        print("omitted", j, Counter(a.values()))


if __name__ == "__main__":
    scalars()
    margins()
    run()
