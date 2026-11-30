"""Check product-level bounds and index sampling against an exact old-clause walk."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples


def base_displacements(rows):
    walks = []
    for c, scope in enumerate(rows):
        x, y = divmod(c, 5)
        weights = Counter()
        for other, target in enumerate(rows):
            a, b = divmod(other, 5)
            weights[(a - x) % 5, (b - y) % 5] += len(scope & target)
        assert sum(weights.values()) == 15
        walks.append(weights)
    assert all(walk == walks[0] for walk in walks)
    return walks[0]


def check_product_levels():
    clauses = range(25)
    piece = [(a, b, a, b) for a, b in product(clauses, repeat=2)]
    assert all(len({c[j] for c in piece}) == 25 for j in range(4))
    levels = {}
    for size in range(5):
        for kept in combinations(range(4), size):
            fibers = Counter(tuple(c[j] for j in kept) for c in piece)
            projection = Fraction(sum(n * n for n in fibers.values()),
                                  len(piece) * 25 ** (4 - size))
            lower = sum(mass for coords, mass in levels.items()
                        if set(coords) < set(kept))
            levels[kept] = projection - lower
    by_order = [sum(mass for coords, mass in levels.items() if len(coords) == size)
                for size in range(5)]
    assert by_order == [Fraction(n, 625) for n in (1, 0, 48, 0, 576)]
    bounds = []
    for d in range(1, 5):
        low_bound = min(1, Fraction(comb(4, d) * len(piece), 25 ** d))
        assert sum(by_order[:5 - d]) <= low_bound
        high_norm = Fraction(1, 3) ** (5 - d)
        bounds.append(high_norm + (1 - high_norm) * low_bound)
    assert bounds == [1, 1, Fraction(19, 75), Fraction(209, 625)]
    return bounds


def check_index_sampling(rows, index_count):
    # Two complementary soft memberships at each old clause and index.
    probs = [[(c + 3 * i + c * i) % 9 for i in range(index_count)]
             for c in range(len(rows))]
    iid, distinct, variance = 0, 0, 0
    for c, d in product(range(len(rows)), repeat=2):
        weight = len(rows[c] & rows[d])
        if not weight:
            continue
        for offset, sign in ((0, 1), (8, -1)):
            left = [offset + sign * n for n in probs[c]]
            right = [offset + sign * n for n in probs[d]]
            total_left, total_right = sum(left), sum(right)
            same_index = sum(a * b for a, b in zip(left, right))
            iid += weight * total_left * total_right
            distinct += weight * (total_left * total_right - same_index)
            variance += weight * sum((index_count * a - total_left) *
                                     (index_count * b - total_right)
                                     for a, b in zip(left, right))
    normalizer = 25 * 15 * 8 ** 2
    iid = Fraction(iid, normalizer * index_count ** 2)
    distinct = Fraction(distinct, normalizer * index_count * (index_count - 1))
    correction = Fraction(variance, normalizer * index_count ** 3 * (index_count - 1))
    assert 0 < distinct < iid <= 1
    assert distinct + correction == iid
    return distinct, iid


if __name__ == "__main__":
    rows = [set(scope) for scope in transversal_triples()]
    walk = base_displacements(rows)
    collision = Fraction(sum(weight ** 2 for weight in walk.values()), 15 ** 2)
    assert collision == Fraction(7, 75)
    retained = collision ** 2
    bounds = check_product_levels()
    assert retained == Fraction(49, 5625) < min(bounds)
    print("Four-copy retention", retained, "and bounds", *bounds)
    for index_count in (60, 73):
        print("Index count", index_count, "distinct and iid", *check_index_sampling(rows, index_count))
