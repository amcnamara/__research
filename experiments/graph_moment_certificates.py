"""Check the graphical moment criterion and the flat-supported two-output maps."""

from itertools import combinations, product
from random import Random

from quadratic_pair_dichotomy import rank


def hull(points):
    if not points:
        return set()
    base = points[0]
    differences = {0}
    for p in points[1:]:
        differences |= {d ^ p ^ base for d in differences}
    return {d ^ base for d in differences}


def graph_test(colors, p):
    rows = [x | y << p for x, y in enumerate(colors)]
    cols = [sum((r >> j & 1) << x for x, r in enumerate(rows)) for j in range(p+2)]
    vals = [(1 << len(rows)) - 1] + cols
    vals += [a & b for a, b in combinations(cols, 2)]
    return rank(vals) > rank(vals[:-1])


def check_coloring(table):
    size = len(table)
    degree = size.bit_length() - 1
    sets = [hull([i for i, c in enumerate(table) if c == v]) for v in (1, 2, 3)]
    pairwise = all(a & b for a, b in combinations(sets, 2))
    common = bool(set.intersection(*sets))
    assert pairwise == common
    full = list(table) + [0] * (7*size)
    assert graph_test(full, degree + 3) == common
    return common


if __name__ == "__main__":
    rng = Random(8301)
    positives = 0
    cases = list(product([1, 2, 3], repeat=4))
    cases += [tuple(rng.randrange(1, 4) for _ in range(8)) for _ in range(160)]
    cases += [tuple(rng.randrange(1, 4) for _ in range(16)) for _ in range(160)]
    for case in cases:
        positives += check_coloring(case)
    all_hulls = next(table for table in cases if len(table) == 16 and all(
        len(hull([i for i, c in enumerate(table) if c == v])) == 16 for v in (1, 2, 3)))
    assert all((a ^ b ^ c) < 16 for a in range(16) for b in range(16) for c in range(16))
    print(len(cases), "flat colorings;", positives, "positive moment certificates; full-hull table", all_hulls)
