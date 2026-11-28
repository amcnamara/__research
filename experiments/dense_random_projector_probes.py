"""Exact block adjoints and accessible test-sign oppositions for projected probes."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from regular_native_minority_kernel import inverse
from sparse_projector_seeds_on_a_native_ring import BLOCK, GAUGE, V, W, matrices


Q = (114, 0, 43, 64, 0, 0, 7, 0)
R = (126, 0, 13, 0, 64, 0, 177, 0)
F = (32, 0, 22, 24, 7, 0, 4, 15)
H = (32, 0, 26, 8, 17, 0, 28, 9)


def dot(left, right):
    return sum(a*b for a, b in zip(left, right, strict=True))


def check_block():
    c, m = matrices(BLOCK)
    coeffs = []
    for test, adjoint in ((Q, F), (R, H)):
        assert min(test) == 0
        assert all(dot(test, direction) == 0 for direction in (V, W, GAUGE))
        assert tuple(dot(row, adjoint) for row in m) == test
        coeffs.append((*adjoint, *(-dot(row, adjoint) for row in c)))
    a, b = coeffs
    covariance = dot(a, a), dot(a, b), dot(b, b)
    assert covariance == (6158, 5474, 10414)
    assert 2*covariance[1]**2 < covariance[0]*covariance[2]
    # Omit the two port coordinates which have zero coefficient in both rows.
    counts = {(0, 0): 1}
    for x, y in zip(a, b, strict=True):
        if x == y == 0:
            continue
        nxt = Counter()
        for (u, v), multiplicity in counts.items():
            nxt[u+x, v+y] += multiplicity
            nxt[u-x, v-y] += multiplicity
        counts = nxt
    opposite = sum(count for (u, v), count in counts.items() if u*v < 0)
    ties = sum(count for (u, v), count in counts.items() if u*v == 0)
    assert (sum(counts.values()), opposite, ties) == (4194304, 1057292, 59936)
    assert 4*opposite > sum(counts.values())
    # Positive-density example via the displayed binomial tail inequality.
    gap = Fraction(999, 4000) - Fraction(1, 8) - Fraction(1, 100)
    assert 2*gap**2 - Fraction(9, 1000) > Fraction(1, 64)
    print(f"Gaussian covariance {covariance}; {opposite} opposing fair-sign seeds out of "
          f"{sum(counts.values())}, with {ties} ties excluded.")


def check_global_adjoints(b=3):
    labels = []
    rows = []
    for j in range(b):
        mapping = []
        for i in range(1, 9):
            if i in (2, 6):
                label = 1 + (j + (i == 6)) % b
            else:
                label = b + 1 + 6*j + (1, 3, 4, 5, 7, 8).index(i)
            mapping.append(label)
        labels.append(mapping)
        rows.extend(tuple((1 if v > 0 else -1)*mapping[abs(v)-1] for v in row) for row in BLOCK)
    c, m = matrices(rows)
    inv = inverse(m)
    block_supports = []
    old_count = len(m)
    checked = 0
    for j, mapping in enumerate(labels):
        support = set()
        for test in (Q, R):
            # Solve full-ring covariance times the embedded test, independently
            # of the proposed compact adjoint, then inspect every raw seed.
            at_old = [sum(test[i]*row[mapping[i]-1] for i in range(8)) for row in inv]
            at_all = at_old + [-dot(row, at_old) for row in c]
            indices = {i for i, value in enumerate(at_all) if value}
            assert {i for i in indices if i < b} == set()
            assert {i for i in indices if i >= old_count} == set(
                range(old_count + 16*j, old_count + 16*(j+1)))
            assert len(indices) == 22
            support.update(indices)
            checked += len(at_all)
        block_supports.append(support)
    assert all(a.isdisjoint(b) for a, b in combinations(block_supports, 2))
    print(f"Full {len(m)}-old-site ring inverse: {checked} raw coefficients, "
          f"{len(block_supports)} disjoint blocks of 22 signals.")


def check_lines():
    # Integral two-probe planar example. Check the extreme-ray bound with
    # adversarial target directions and exact zero ties in the sign products.
    x = ((1, 0), (1, 1), (2, -1), (2, 3), (1, -4))
    y = ((0, 1), (1, -1), (3, -1), (1, 3), (-3, 2))
    def bad(direction):
        return sum(dot(a, direction)*dot(b, direction) < 0 for a, b in zip(x, y, strict=True))
    endpoints = [(-a[1], a[0]) for a in (*x, *y)]
    optimum = min(bad(direction) for direction in endpoints)
    for direction in product(range(-8, 9), repeat=2):
        if any(direction):
            assert bad(direction) >= optimum
    print(f"Optimized two-probe sign control: {len(endpoints)} boundary lines.")


if __name__ == "__main__":
    check_block()
    check_global_adjoints()
    check_lines()
