"""Independent local sign polynomials on the cube with one edge subdivided.

The small witness uses only unions of two incident-edge stars. All laws there
are explicit lists of full solutions with the defect moved to an unused vertex.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product

import numpy as np

edges = [
    (u, v)
    for u in range(8)
    for v in range(u + 1, 8)
    if (u ^ v).bit_count() == 1 and (u, v) != (0, 1)
] + [(0, 8), (1, 8)]
star = [sum(1 << k for k, e in enumerate(edges) if i in e) for i in range(9)]


def par(x):
    return x.bit_count() & 1


def syndrome(s):
    return 256 ^ sum(par(s & t) << i for i, t in enumerate(star))


Q = Counter(map(syndrome, range(8192)))
assert set(Q.values()) == {32}


def owner(x):
    return 2 + (x & 1)


def pair(x):
    i = owner(x)
    return tuple(sorted([x, x ^ 256 ^ (1 << i)]))


trees = sorted(set(map(pair, Q)))
assert len(trees) == 128
assert star[2] & star[3]


def subsets(mask):
    return [x for x in range(mask + 1) if x & ~mask == 0]


def components(deleted):
    left = set(range(9))
    parts = []
    while left:
        seen = {left.pop()}
        while True:
            add = set()
            for k, (a, b) in enumerate(edges):
                if not (deleted >> k) & 1 and ((a in seen) != (b in seen)):
                    add.update({a, b} - seen)
            if not add:
                break
            seen |= add
            left -= add
        parts.append(seen)
    return sorted(parts, key=len, reverse=True)


def proper_pruning(i):
    A = star[i]
    big, removed = components(A)
    assert removed == {i}
    for j in range(13):
        if not (1 << j) & A:
            assert components(A | 1 << j) == [big, removed]


def rows_at_union(i, j, vectors):
    support = star[i] | star[j]
    giant = components(support)[0]
    assert len(giant) > 4
    laws = []
    for v in sorted(giant):
        projection = Counter(x & support for x in vectors[1 << v])
        assert sum(projection.values()) == 32
        assert all(par(x & star[i]) == 0 and par(x & star[j]) == (j == 8) for x in projection)
        laws.append(projection)
    assert all(law == laws[0] for law in laws)
    return laws[0]


def local_payments(i, vectors):
    """Literal averaging on the cylinder, without Fourier inversion."""
    A = star[i]
    bits = np.arange(8192, dtype=np.int32)
    out = {}
    for j in range(9):
        law = rows_at_union(i, j, vectors)
        support = A | star[j]
        # Only the exposed answer and sign restriction to this union enter.
        for b in subsets(A):
            lookup = np.zeros((8192, 2), dtype=np.int16)
            for x, n in law.items():
                for y in subsets(star[j] & ~A):
                    actual = b | y
                    lookup[x ^ actual, par(actual & star[j])] += n
            vals = lookup[bits & support]
            if j == 0:
                out[b] = (vals.sum(axis=1), [])
            M, v = out[b]
            assert np.array_equal(M, vals.sum(axis=1))
            v.append(vals)
    return out


def transform(values):
    vals = np.copy(values)
    width = 1
    while width < len(vals):
        lo, hi = vals.reshape(-1, 2, width).transpose(1, 0, 2)
        lo[:], hi[:] = lo + hi, lo - hi
        width *= 2
    return vals


def check():
    vectors = {q: [] for q in Q}
    for s in range(8192):
        vectors[syndrome(s)].append(s)
    truth = np.array(list(map(syndrome, range(8192))), dtype=np.int32)
    weight = np.array([x.bit_count() for x in range(512)], dtype=np.int32)
    remaining = np.ones(8192, dtype=bool)
    leaves = zeros = bad = 0
    full_degree = 0
    for i in (2, 3):
        proper_pruning(i)
        A = star[i]
        out = local_payments(i, vectors)
        rest = np.array(subsets(8191 ^ A))
        assert len(rest) == 1024
        low = {s & ~A for s in star if s != A}
        assert len(low) == 8 and 0 not in low
        for targets in trees:
            if owner(targets[0]) != i:
                continue
            tree_bad = np.zeros(8192, dtype=bool)
            total = np.zeros(8192, dtype=np.int32)
            raw = np.zeros_like(total)
            for b, (M, v) in out.items():
                leaves += 1
                (goal,) = [q for q in targets if q >> i & 1 == par(b)]
                local = weight[truth[b | rest] ^ 256 ^ goal] - 1
                assert local.min() == 0 and local.sum() == 3 * len(local)
                factor = 5 + 3 * (-1) ** par(b)
                raw[b | rest] = factor * local
                moved = (
                    sum(
                        count[:, 1 ^ ((goal >> j) & 1)].astype(np.int32)
                        for j, count in enumerate(v)
                    )
                    - M
                )
                assert set(M) == {0, 8}
                assert (moved[M == 0] == 0).all()
                zeros += np.count_nonzero(M == 0)
                assert np.array_equal(moved, M * (weight[truth ^ goal] - 1))
                total += factor * moved
                fail = (M != 0) & (moved <= 0)
                assert np.array_equal(fail, truth == goal) and fail.sum() == 32
                tree_bad |= fail
                bad += fail.sum()
                # Work directly on the remaining signs for every exposed signing.
                for shift in subsets(A):
                    chosen = shift | rest
                    if not M[shift]:
                        continue
                    values = moved[chosen] // 8
                    assert values.sum() == 3 * 1024
                    assert ((values - 3) ** 2).sum() == 2 * 1024
                    spectrum = transform(values)
                    assert spectrum[0] == 3 * 1024
                    assert {rest[k] for k in np.flatnonzero(spectrum) if k} == low
                    assert set(abs(spectrum[1:])) == {0, 512}
                    assert (
                        F(int(spectrum[1:] @ spectrum[1:]), int(spectrum[0]) ** 2)
                        == F(2, 9)
                        < F(1, 4)
                    )
            # Sum over answer cylinders in the original assignment space.
            assert np.array_equal(tree_bad, total < 0)
            assert (total < 0).sum() == 64
            fourier = transform(raw)
            assert fourier[0] == 15 * 8192 and F(int(fourier[A]), int(fourier[0])) == F(3, 5)
            degree = max(int(u).bit_count() for u in np.flatnonzero(fourier))
            assert degree <= 6
            full_degree = max(full_degree, degree)
            assert (tree_bad & ~remaining).sum() == 0
            if leaves == 1024:
                assert remaining.sum() == 64
            remaining &= ~tree_bad
    print(
        "leaves, zero cylinders, bad entries, joint survivors, degree",
        leaves,
        zeros,
        bad,
        remaining.sum(),
        full_degree,
    )
    assert (leaves, zeros, bad, remaining.sum(), full_degree) == (1024, 2**22, 2**15, 0, 6)


def doubled():
    # Inject the same 13 roles into 17 names, then choose one of two copies per role.
    # Both star maps are affine over bits, so test 0 and all basis vectors.
    width = 17
    positions = [(7 * i + 3) % width for i in range(13)]
    basis = [0] + [1 << i for i in range(width)]
    samples = [
        (
            x | (((1 << width) - 1) ^ x) << width,
            sum((x >> p & 1) << i for i, p in enumerate(positions)),
        )
        for x in basis
    ]
    seen = set()
    for choice in range(8192):
        where = [p + width * ((choice >> i) & 1) for i, p in enumerate(positions)]
        assert len(set(where)) == 13
        seen.add(tuple(where))
        rows = [sum(1 << where[i] for i in range(13) if mask >> i & 1) for mask in star]
        for both, old in samples:
            right = 256 ^ sum(par(both & row) << j for j, row in enumerate(rows))
            assert right == syndrome(old ^ choice) and par(right)
    # A pair used twice cancels. Symmetric difference cannot raise degree.
    for x in (0, 1, 7, 170, 1023, 8191):
        for y in range(8192):
            assert (x ^ y).bit_count() <= x.bit_count() + y.bit_count()
            for b in (0, 5461):
                assert par(x & b) ^ par(y & (8191 ^ b)) == par((x ^ y) & b) ^ par(y)
    assert len(seen) == 8192
    print("doubled placements and affine basis comparisons", len(seen), len(seen) * len(samples))


def constants():
    for m in (2**19, 2**19 + 513, 2**31, 2**48):
        for L, d in product((1, m // 2**18), (3, m // 512)):
            assert 194 * (L - 1) + d <= m // 256
            for u in (0, L - 1):
                for n in (0, 128 * u):
                    assert u + F(65, 128) * n <= 66 * u
                    assert F(193, 128) * n + u <= 194 * u
            for p in (67 * L, 256 * L):
                assert (1 << 129) * 3**256 * 20 * 4 * (p - 1) * 162 <= 2**558 * L
                assert p >= L + 66 * (L - 1) + 66
            assert L + 194 * L < 256 * L
    # Check the radial inequality at the smaller threshold by exact squaring.
    for s in range(6, 25):
        # 160((3-2√2)s - 2 + 3√2/4) - (3-2√2)(s+3)^2.
        a = 160 * (3 * s - 2) - 3 * (s + 3) ** 2
        b = 160 * 2 * s - 120 - 2 * (s + 3) ** 2
        assert a > b > 0 and a * a > 2 * b * b
    assert 780 - 558 - 1 - 194 == 27 and F(1, 2**26) < 1 - F(1, 2**27)
    print("spectral threshold 160, original exponent 256L, adjusted 67L")


if __name__ == "__main__":
    check()
    constants()
    doubled()
