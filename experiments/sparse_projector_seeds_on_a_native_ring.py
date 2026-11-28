"""Exact port responses and sparse projector checks on a connected signed NAE ring."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm

from regular_native_minority_kernel import inverse, loss


BLOCK = (
    (1, -3, 6), (3, -4, 5), (4, 7, -8), (-4, 5, 8),
    (1, 2, -7), (1, -5, 7), (1, -3, 5), (2, 5, -7),
    (-2, 4, 7), (2, 5, -6), (-3, 5, 7), (2, -3, 7),
    (-1, 4, 7), (-1, 3, 4), (-5, 6, 7), (1, 2, -4),
)
GAUGE = (-1, -1, 1, 1, -1, -1, 1, -1)
V = (-23249, 154575, 20855, 25083, -17060, 35843, 21187, 29471)
W = (-23016, 35843, 39926, 15045, 59278, 269373, -7982, -12390)


def matrices(rows):
    n = max(abs(v) for row in rows for v in row)
    c = [[int(i in row) - int(-i in row) for i in range(1, n+1)] for row in rows]
    m = [[int(i == j) + sum(r[i]*r[j] for r in c) for j in range(n)] for i in range(n)]
    return c, m


def check_connectivity(m):
    n = len(m)
    for removed in range(n):
        seen = {next(i for i in range(n) if i != removed)}
        while True:
            grown = seen | {j for i in seen for j in range(n) if j != removed and m[i][j]}
            if seen == grown:
                break
            seen = grown
        assert len(seen) == n-1


def check_response():
    _, m = matrices(BLOCK)
    check_connectivity(m)
    for col, port in ((V, 2), (W, 6)):
        assert [sum(a*b for a, b in zip(row, col, strict=True)) for row in m] == [
            852169 * int(i == port) for i in range(1, 9)]
    cuts = sorted({Fraction(-x, y) for x, y in zip(V, W, strict=True)})
    assert len(cuts) == 8
    samples = [cuts[0]-1, cuts[-1]+1, *cuts, *[(a+b)/2 for a, b in zip(cuts, cuts[1:])]]
    patterns = set()
    for values in [W, *[tuple(x+t*y for x, y in zip(V, W, strict=True)) for t in samples]]:
        zeros = [i for i, x in enumerate(values) if x == 0]
        assert len(zeros) <= 1
        for ties in product((-1, 1), repeat=len(zeros)):
            z = [1 if x > 0 else -1 for x in values]
            for i, val in zip(zeros, ties, strict=True):
                z[i] = val
            patterns.update((tuple(z), tuple(-x for x in z)))
    hist = Counter(loss(BLOCK, z) for z in patterns)
    assert hist == {2: 2, 3: 8, 4: 6}
    assert loss(BLOCK, GAUGE) == 10
    perfect = {w for w in product((-1, 1), repeat=8) if not loss(BLOCK, w)}
    assert perfect == {(-1,)*8, (1,)*8}
    print(f"Two-port response: {len(patterns)} sign patterns, loss histogram {dict(sorted(hist.items()))}.")


def check_thresholds():
    normals = tuple(zip(V, W, GAUGE, strict=True))

    def cross(a, b):
        return tuple(a[(i+1) % 3]*b[(i+2) % 3] - a[(i+2) % 3]*b[(i+1) % 3]
                     for i in range(3))

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b, strict=True))

    dets = [abs(dot(c, cross(a, b))) for a, b, c in combinations(normals, 3)]
    assert len(dets) == 56 and min(dets) == 11930366
    patterns = set()
    for i, j in combinations(range(8), 2):
        ray = cross(normals[i], normals[j])
        for orientation, at_i, at_j in product((-1, 1), repeat=3):
            z = [orientation * (1 if dot(ray, row) > 0 else -1) for row in normals]
            z[i], z[j] = at_i, at_j
            patterns.add(tuple(z))
    hist = Counter(loss(BLOCK, z) for z in patterns)
    assert hist == {2: 6, 3: 14, 4: 14, 5: 4, 6: 12, 7: 2, 8: 2, 10: 2, 11: 2}
    print(f"All {len(patterns)} two-port response patterns with a fitted threshold lose at least two rows.")


def check_ring(b=3):
    rows = []
    solution = {}
    for j in range(b):
        local = []
        for i in range(1, 9):
            if i in (2, 6):
                label = 1 + (j + (i == 6)) % b
            else:
                label = b + 1 + 6*j + (1, 3, 4, 5, 7, 8).index(i)
            local.append(label)
            assert solution.setdefault(label, GAUGE[i-1]) == GAUGE[i-1]
        for row in BLOCK:
            rows.append(tuple((1 if v > 0 else -1)*GAUGE[abs(v)-1]*local[abs(v)-1] for v in row))
    n = 7*b
    assert len(rows) == 16*b and len(set(tuple(sorted(map(abs, r))) for r in rows)) == len(rows)
    assert loss(rows, [solution[i] for i in range(1, n+1)]) == 0
    c, m = matrices(rows)
    check_connectivity(m)
    inv = inverse(m)
    denom = lcm(*(value.denominator for row in inv for value in row))
    old = [tuple(int(v*denom) for v in row) for row in inv]
    columns = old + [tuple(-sum(x*y for x, y in zip(line, row, strict=True)) for line in old)
                     for row in c]
    for col in columns:
        assert loss(rows, [1 if x >= 0 else -1 for x in col]) >= 2*(b-1)
    pairs = 0
    for first, second in combinations(columns, 2):
        for coefficient in (-1, 2):
            word = [1 if x + coefficient*y >= 0 else -1 for x, y in zip(first, second, strict=True)]
            assert loss(rows, word) >= 2*(b-2)
            pairs += 1
    assert loss(rows, [1]*n) == 10*b
    print(f"Ring of {b} switched blocks: {len(columns)} columns, {pairs} two-column combinations, "
          "all bounds and all vertex-deletion checks passed.")


if __name__ == "__main__":
    check_response()
    check_thresholds()
    check_ring()
