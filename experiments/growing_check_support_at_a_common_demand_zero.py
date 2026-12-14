"""Structural checks for the common-zero problem with large check support.

No large-instance search or physical emitter is needed in these controls.
The support checker takes arbitrary checks but needs a short-block order.
"""

from fractions import Fraction
from itertools import combinations, product

from dense_checks_on_numbered_demand_intervals import checks, columns, projective
from joint_cover_on_reindexed_demand_checks import basis, solve


def local_support(q, rows, n, groups, distance):
    """Sufficient condition on every restriction of the check space.
    Enumerate supports, testing existence by Gaussian elimination.
    """
    if sorted(i for g in groups for i in g) != list(range(n)):
        raise ValueError("not a partition")
    for g in groups:
        perp = basis(q, [[row[i] for i in g] for row in rows], len(g))
        for w in range(1, min(len(g) + 1, distance)):
            for c in combinations(range(len(g)), w):
                if basis(q, [[row[i] for i in c] for row in perp], w):
                    return False
    return True


def shorten(q, c):
    """Take a codimension-one generator prefix with no zero columns."""
    m = len(c[0])
    absent = next(x for x in projective(q, m) if x not in c)
    i = absent.index(1)
    out = [tuple((x[j] - x[i] * absent[j]) % q for j in range(m) if i != j) for x in c]
    assert all(any(col) for col in out)
    return out


def block_test():
    # A repetition equality admits a short mixed check, but no weight-one
    # restriction when the independent local space sees every position.
    assert local_support(3, [(1, 2, 0, 0), (0, 0, 1, 2)], 4, [(0, 1), (2, 3)], 2)
    assert not local_support(3, [(1, 0, 0, 2)], 4, [(0, 1), (2, 3)], 2)
    n = 110
    for move in (1, 2):
        c = columns()
        c[5][0], c[5][move] = c[5][move], c[5][0]
        h = {q: checks(q, c[q]) for q in c}
        ans = solve(h, n)
        assert ans.uncovered == move - 1
        for q in c:
            small = shorten(q, c[q])
            w = checks(q, small)
            assert local_support(q, w, n, [range(n)], 2)
            assert not local_support(q, w, n, [range(n)], 3)
            assert local_support(q, h[q], n, [range(n)], 3)
            assert len(w) == len(h[q]) + 1
        # Fifteen labels suffice on K15, while every K16 labeling has
        # an old zero. Give the sixteenth vertex the first label again.
        for vertices in (15, 16):
            labels = [i % 15 for i in range(vertices)]
            edges = tuple(combinations(range(vertices), 2))
            outer = {q: [(labels[i] - labels[j]) % q for i, j in edges] for q in c}
            holes = [i for i in range(len(edges)) if not (outer[3][i] or outer[5][i])]
            assert len(holes) == vertices - 15
            if ans.pair:
                shifts = dict(zip((3, 5), ans.pair, strict=True))
                assert all(
                    sum(x * y for x, y in zip(row, shifts[q], strict=True)) % q == 0
                    for q in h
                    for row in h[q]
                )
                assert all(
                    any((outer[q][i] + (shifts[q][j] if i in holes else 0)) % q for q in c)
                    for i in range(len(edges))
                    for j in range(n)
                )
            print("Block", move, vertices, len(edges), n * len(edges), len(holes), ans.uncovered)


def min_mono(q):
    # Dynamic programming over the sizes of q color classes on 15 labels.
    costs = {0: 0}
    for _ in range(q):
        costs = {
            i: min(costs[j] + (i - j) * (i - j - 1) // 2 for j in costs if j <= i)
            for i in range(16)
        }
    return costs[15]


def bounds():
    # Exact bases of the three fixed-message bounds, per unit of target rank.
    assert (min_mono(5), min_mono(3)) == (15, 30)
    assert 105 + 19 * 105 == 2100
    assert 21 - 2 == 19 and 19 * 15 >= 12 * 21 and 19 * 30 >= 24 * 21
    terms = [Fraction(14, 15) ** 100, Fraction(2, 3) ** 12, Fraction(4, 5) ** 24]
    assert all(30 * p < 1 for p in terms)
    assert Fraction(14, 2**18) + Fraction(28, 2**14) < Fraction(1, 512)
    # Powers of two only, conservative upper bound at m=2000.
    m = 2000
    assert 2 ** (m // 100) > 10
    assert 2 ** (m // 200) > 10 * 2 ** ((m + 511) // 512)
    assert 2 ** (m - m // 100) > 10
    print("Minimum monochromatic counts", min_mono(5), min_mono(3))
    print("Fixed message times 30", *[round(float(30 * p), 8) for p in terms])


def short_examples():
    # Direct comparison with all old vertex assignments, including zero.
    for v in range(2, 5):
        e = tuple(combinations(range(v), 2))
        generators = {
            q: [[(int(i == a) - int(i == b)) % q for a, b in e] for i in range(1, v)]
            for q in (3, 5)
        }
        result = solve({q: basis(q, g, len(e)) for q, g in generators.items()}, len(e))
        # Projective pairs omit the two axes. Count all proper labelings
        # with vertex 0 pinned to (0,0) and neither component identically 0.
        want = sum(
            all(a != b for a, b in combinations((0,) + tail, 2))
            and any(a % 3 for a in tail)
            and any(a % 5 for a in tail)
            for tail in product(range(15), repeat=v - 1)
        )
        assert want == 8 * result.uncovered
        print("Old labels", v, want, result.uncovered)


if __name__ == "__main__":
    bounds()
    short_examples()
    block_test()
