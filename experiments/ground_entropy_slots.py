"""Rational enclosures for native slot permanents, and a planar defect census."""

from functools import cache
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod


GROUND = (125, 400, 320, 64)
Q = F(578, 353)
B = (1 + Q * Q) / (2 * Q)
NOISY = tuple(Q ** (i * (3 - i)) * B ** (3 - i) for i in range(4))


@cache
def slot_bounds(table):
    """Rational activities bounding each of the reciprocal cubic roots."""
    d = len(table) - 1
    if d == 0:
        return (), ()
    if d == 1:
        activity = F(table[1], table[0])
        return (activity,), (activity,)
    a = [F(value, factorial(j) * table[0]) for j, value in enumerate(table)]
    assert all(a[j] ** 2 > 4 * a[j - 1] * a[j + 1] for j in range(1, d))

    def alternating(x):
        value = a[-1]
        for coefficient in reversed(a[:-1]):
            value = coefficient - x * value
        return value

    marks = [F(0)] + [2 * a[i - 1] / a[i] for i in range(1, d + 1)]
    lower, upper = [], []
    for index, (left, right) in enumerate(zip(marks, marks[1:])):
        sign = (-1) ** index
        assert sign * alternating(left) > 0 and sign * alternating(right) < 0
        for _ in range(96):
            mid = (left + right) / 2
            value = sign * alternating(mid)
            if value > 0:
                left = mid
            elif value < 0:
                right = mid
            else:
                left = right = mid
                break
        assert left > 0
        lower.append(1 / right)
        upper.append(1 / left)
    return tuple(lower), tuple(upper)


def assignment_weight(edges, tables, word):
    occ = [0] * len(tables)
    for i, (u, v) in enumerate(edges):
        if word >> i & 1:
            occ[u] += 1
            occ[v] += 1
    return prod(t[k] for t, k in zip(tables, occ))


def sector_permanent(edges, tables, colors, j, pins, endpoint):
    """Build the actual completed matrix and calculate its permanent by row DP."""
    sides = [[], []]
    for v, (table, color) in enumerate(zip(tables, colors)):
        sides[1 - color].extend(('s', v, i) for i in range(len(table) - 1))
    for i, (u, v) in enumerate(edges):
        assert colors[u] != colors[v]
        for a in (u, v):
            sides[colors[a]].append(('p', i, a))
    holes = len(edges) - j
    for color in range(2):
        sides[color].extend(('d', color, i) for i in range(holes))
    left, right = sides
    assert len(left) == len(right) == 3 * len(edges) - j

    def bond(u, v):
        if u[0] > v[0]:
            u, v = v, u
        if u[0] == 'p' and v[0] == 'p':
            return int(u[1] == v[1] and pins[u[1]] != 1)
        if u[0] == 'p' and v[0] == 's' and u[2] == v[1] and pins[u[1]] != 0:
            return slot_bounds(tables[v[1]])[endpoint][v[2]]
        return int(u[0] == 'd' and v[0] == 's')

    rows = []
    for u in left:
        values = [(i, bond(u, v)) for i, v in enumerate(right)]
        rows.append([(i, val) for i, val in values if val])
    rows.sort(key=len)

    @cache
    def count(mask):
        pos = mask.bit_count()
        if pos == len(rows):
            return 1
        return sum(val * count(mask | (1 << i)) for i, val in rows[pos]
                   if not mask >> i & 1)

    return F(count(0), factorial(holes) ** 2) * prod(t[0] for t in tables)


def check_permanents():
    checked = 0
    for spectrum in (GROUND, NOISY):
        # Parallel variables between two true ternary factors; one-site and
        # two-site contractions; and a ternary joined to three unary leaves.
        for repetition in (1, 3):
            table = tuple(x ** repetition for x in spectrum)
            examples = [
                ([(0, 1)] * 3, [table, table], [0, 1]),
                ([(0, 1)] * 2, [table[1:], table[:3]], [0, 1]),
                ([(0, 1)], [table[2:], table[:2]], [0, 1]),
                ([(0, i) for i in (1, 2, 3)], [table] + [(1, 1)] * 3, [0, 1, 1, 1]),
            ]
            for edges, tables, colors in examples:
                e = len(edges)
                for pins in product((-1, 0, 1), repeat=e):
                    for j in range(e + 1):
                        exact = sum(assignment_weight(edges, tables, word)
                                    for word in range(1 << e)
                                    if word.bit_count() == j and all(
                                        val == -1 or (word >> i & 1) == val
                                        for i, val in enumerate(pins)))
                        low, high = [sector_permanent(edges, tables, colors, j, pins, side)
                                     for side in (0, 1)]
                        assert low <= exact <= high
                        assert high - low <= F(exact, 2 ** 68)
                        checked += 1
    return checked


def count_perfect(edge_list, sites):
    if not sites:
        return 1
    v = min(sites)
    return sum(count_perfect(edge_list, sites - {u, w}) for u, w in edge_list
               if v in (u, w) and u in sites and w in sites)


def defect_census(edges, pins):
    vertices = set(x for edge in edges for x in edge)
    incident = {v: [i for i, edge in enumerate(edges) if v in edge] for v in vertices}
    assert all(len(es) == 3 for es in incident.values())
    m = len(vertices)
    totals = [0] * (m + 1)
    for size in range(m + 1):
        for defective in combinations(sorted(vertices), size):
            healthy = vertices - set(defective)
            for patterns in product((0, 3, 5, 6, 7), repeat=size):
                assigned = dict(pins)
                weight = GROUND[1] ** len(healthy)
                consistent = True
                for v, pattern in zip(defective, patterns):
                    weight *= GROUND[pattern.bit_count()]
                    for j, i in enumerate(incident[v]):
                        value = pattern >> j & 1
                        if i in assigned and assigned[i] != value:
                            consistent = False
                        assigned[i] = value
                if not consistent:
                    continue
                covered = [v for i, bit in assigned.items() if bit for v in edges[i]
                           if v in healthy]
                if len(covered) != len(set(covered)):
                    continue
                residual = [edge for i, edge in enumerate(edges) if i not in assigned]
                totals[size] += weight * count_perfect(residual, healthy - set(covered))
    return totals


def check_defects():
    # All six edges of planar K4, whose line-incidence clause model has both
    # odd cycles and three perfect matchings. Test pins even when they conflict.
    edges = list(combinations(range(4), 2))
    word_info = []
    for word in range(1 << len(edges)):
        degrees = [sum(word >> i & 1 for i, edge in enumerate(edges) if v in edge)
                   for v in range(4)]
        word_info.append((sum(d != 1 for d in degrees), prod(GROUND[d] for d in degrees)))
    test_pins = [{}] + [{i: b} for i in range(6) for b in (0, 1)]
    test_pins += [{0: 1, 1: 1}, {0: 0, 5: 1}]
    for pins in test_pins:
        direct = [0] * 5
        for word, (defects, weight) in enumerate(word_info):
            if all((word >> i & 1) == b for i, b in pins.items()):
                direct[defects] += weight
        assert direct == defect_census(edges, pins)
    assert defect_census(edges, {})[0] == 3 * 400 ** 4
    for r in (1, 8, 32):
        total = sum(w ** r for _, w in word_info)
        for cap in range(5):
            discarded = sum(w ** r for s, w in word_info if s > cap)
            assert F(discarded, total) <= 64 * F(4, 5) ** (r * (cap + 1))
    return len(test_pins)


if __name__ == '__main__':
    cases = check_permanents()
    pin_censuses = check_defects()
    print(f'{cases} pinned cardinality sectors bracketed by direct rational permanents')
    print(f'{pin_censuses} K4 pin cylinders checked by defect patterns and residual matchings')
    print('15 defect-tail bounds checked; K4 has three perfect matchings at zero defects')
