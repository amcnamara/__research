"""Independent signed marginal and adaptive exposure tests on a split K4.

All small thresholds are for testing the implications in the proof. No
large-instance expansion guarantee is inferred from the finite counts.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial

EDGES = ((4, 0), (4, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
STARS = tuple(sum(1 << i for i, e in enumerate(EDGES) if v in e) for v in range(5))
ALL = (1 << 7) - 1
ROOT = STARS[4]
CUT = set()
for s in range(32):
    t = 0
    for j, star in enumerate(STARS):
        if s >> j & 1:
            t ^= star
    CUT.add(t)


@cache
def subsets(mask):
    return tuple(s for s in range(mask + 1) if not s & ~mask)


def chi(s, x):
    return (-1) ** ((s & x).bit_count())


@cache
def components(b):
    groups = [{x} for x in range(5)]
    for i, (u, v) in enumerate(EDGES):
        if b >> i & 1:
            continue
        left = next(s for s in groups if u in s)
        right = next(s for s in groups if v in s)
        if left != right:
            left.update(right)
            groups.remove(right)
    return groups


def defect(x):
    return sum(1 << j for j, s in enumerate(STARS) if (chi(s, x) == 1) == (j == 4))


def density():
    """Enumerate primal solutions after placing the charge defect in the giant."""
    laws = [[x for x in range(128) if defect(x) == 1 << v] for v in range(5)]
    assert all(len(rows) == 8 for rows in laws)
    moments = {}
    for b in range(128):
        if b.bit_count() > 4:
            continue
        giant = max(components(b), key=len)
        assert len(giant) >= 3
        projections = [Counter(x & b for x in laws[v]) for v in giant]
        assert all(pr == projections[0] for pr in projections)
        moments[b] = sum(k * chi(b, a) for a, k in projections[0].items()) // 8
    w = [sum(y * chi(s, x) for s, y in moments.items()) for x in range(128)]
    assert sum(w) == 128
    assert sum(defect(x).bit_count() * t for x, t in enumerate(w)) == 0
    return w


def signed_tests():
    w = density()
    assert min(w) == -5 and max(w) == 7
    total = low = high = 0
    for b in range(128):
        live = {c & ~b for c in CUT}
        for a in subsets(b):
            here = [(x, t) for x, t in enumerate(w) if x & b == a]
            mass = sum(t for _, t in here)
            for s in subsets(ALL ^ b):
                z = sum(t * chi(x, s) for x, t in here)
                total += 1
                assert abs(z) <= 7 * len(here)
                assert z == 0 or s in live
                if (s | b).bit_count() <= 4:
                    low += 1
                    assert abs(z) <= mass
                elif b.bit_count() <= 2 and mass == 0 and z:
                    high += 1
                if (b, a, s) == (ROOT, 0, STARS[2]):
                    assert (mass, z, len(here)) == (0, 32, 32)
    assert total == 4**7 and high > 0
    print("moments, low, zero leaves with tail", total, low, high)


@cache
def prune(b):
    # For this tiny graph the only triggers are boundaries of size at most one.
    while True:
        eligible = []
        for k in (1, 2):
            for part in combinations(range(5), k):
                touch = boundary = 0
                for v in part:
                    touch |= STARS[v]
                    boundary ^= STARS[v]
                if touch & ~b and (boundary & ~b).bit_count() <= 1:
                    eligible.append((k, part, touch))
        if not eligible:
            break
        b |= min(eligible)[-1]
    assert not any((t & ~b).bit_count() == 1 for t in CUT)
    return b


def clauses():
    """The trial bit at name seven makes both sign choices use ternary rows."""
    for true in (0, 1):
        rows = []
        for i, m in enumerate(STARS):
            positions = m | (128 if i == 4 else 0)
            for a in subsets(positions):
                if (a.bit_count() % 2) != (true if i == 4 else 0):
                    rows.append((positions, a))
        assert len(set(rows)) == len(rows) == 20
        for x in range(128):
            trial = x | ((1 - true) << 7)
            assert sum(trial & t == a for t, a in rows) == defect(x).bit_count() >= 1
        assert not any((true << 7) & t == a for t, a in rows)


# Eight times a mean-one density. After a root exposure two different
# three-point biases can appear, depending on the sign of name zero.
def ambient(x):
    return (2 + chi(3, x)) * (4 + 2 * chi(28 if not x & 1 else 100, x))


@cache
def coefficient(b, a, t):
    assert not (b & t)
    points = [(x, ambient(x)) for x in range(256) if x & b == a]
    mass = sum(y for _, y in points)
    if 1024 * mass < 2048:
        return Fraction()
    return Fraction(abs(sum(y * chi(t, x) for x, y in points)) << t.bit_count(), mass)


@cache
def candidates(b):
    return tuple(sorted({t & ~b for t in CUT} - {0}))


def price(pi):
    table = [0]
    for j in pi:
        table += [x | (1 << j) for x in table]

    @cache
    def visit(b, a, u):
        # Enumerate all moves even at a node where stopping is legal.
        weight = cost = 0
        good = False
        for t in candidates(b):
            gain = coefficient(table[b], table[a], table[t])
            if not gain:
                continue
            weight += gain
            spent = u + t.bit_count()
            if spent >= 5:
                cost += gain
                continue
            child = prune(b | t)
            can = True
            for answer in subsets(child ^ b):
                value, suc = visit(child, a | answer, spent)
                cost += gain * value
                can &= suc
            good |= can
        good |= weight <= 1
        assert good or cost > 1
        return cost, good

    return visit(0, 0, 0)


def path_census():
    moves = [s for s in candidates(0) if s.bit_count() == 3]
    follow = [s for s in candidates(ROOT) if s.bit_count() == 3]
    assert candidates(0)[0] == ROOT and (len(moves), len(follow)) == (6, 4)
    fixed = best = charged = first = second = pair = 0
    tests = {}
    for p in permutations(range(8), 7):

        def image(mask, pi=p):
            return sum(1 << j for i, j in enumerate(pi) if mask >> i & 1)

        hits = [image(s) == 7 for s in moves]
        fixed += hits[0]
        best += any(hits)
        if image(ROOT) == 3:
            # Complete composition (2,3), including all four answer strings.
            first += 1
            for a in range(4):
                vals = [coefficient(3, a, image(t)) for t in follow]
                second += vals[0]
                pair += max(vals)
                charged += coefficient(0, 0, 3) * sum(vals)
        tests[p] = price(p)
    n = factorial(8)
    assert fixed == n // comb(8, 3) and best == 6 * fixed
    assert first == n // comb(8, 2)
    assert second == first * 4 * 4 // comb(6, 3) and pair == 4 * second
    assert charged == 2 * 4 * second
    # Apply one planting to two column factors permuted on the ambient names.
    census = Counter()
    for p, (cost, good) in tests.items():
        cost2, good2 = tests[tuple((i + 3) % 8 for i in p)]
        census[cost + cost2 < 1, good, good2] += 1
    assert (True, True, True) in census
    assert (False, False, True) in census
    print("prescribed, maximum, (2,3) mean", fixed, best, Fraction(charged, n))
    print("first hits, second prescribed/max", first, second, pair)
    print("sum below one and two good trees", sorted(census.items()))


def restricted_words():
    """Check the cut and weight window after retaining each affine half-cube."""
    w = density()
    h = [defect(x).bit_count() for x in range(128)]
    counts = Counter()
    degrees = Counter()
    for t in range(1, 128):
        mass = sum(v * chi(t, x) for x, v in enumerate(w))
        value = sum(v * h[x] * chi(t, x) for x, v in enumerate(w))
        if value:
            assert t in CUT and 2 <= t.bit_count() <= 7
            degrees[t.bit_count()] += 1
        if t == 63:
            assert (mass, value) == (0, -64)
        for sign in (-1, 1):
            selected = [x for x in range(128) if chi(t, x) == sign]
            assert len(selected) == 64
            weighted = sum(w[x] for x in selected)
            cost = sum(h[x] * w[x] for x in selected)
            assert 2 * weighted == 128 + sign * mass and 2 * cost == sign * value
            counts[weighted, cost] += 1
    assert counts[64, 0] == 228
    assert degrees == {2: 1, 3: 6, 4: 5, 6: 1}
    print("restricted halves, surviving cut sizes", sum(counts.values()), sorted(degrees.items()))


def threshold():
    # Integer inequalities at the first allowed size account for floor losses.
    for m in (2**19, 2**19 + 1, 3 * 2**18 - 1, 2**24 - 1):
        D = m // 256
        cap = m // 2**18
        assert 2 * 194 * cap <= D and 1024 * D >= 2 * m and 2**19 * cap >= m
        assert 4 * cap * 32 * 8 * 3 < 2 * m
        for z in (1, 2, 9, 512):
            L = m * z
            assert 2 * (541 + 2**14 * z + 2**23 * z) + (z - 1) <= 2**25 * z
            assert L + 2 * m - 2**23 * z * cap <= -8 * L
            assert 2 * m - 2**14 * z * D <= -30 * L
            assert 2 * m - 12 * L <= -10 * L
            assert (D - 2) * 2**23 * z - 1 >= 16384 * L - 1
            assert 2 * 2**23 * z - 2 >= 2**20 * z + 2
            assert 8 * L >= 2**20 * z + 2
            assert 16384 * L - 1 - 10 * L >= 2**20 * z + 2
            assert m - 10 * L <= -9 * L


if __name__ == "__main__":
    signed_tests()
    restricted_words()
    clauses()
    threshold()
    print("pruned sizes", sorted(Counter(prune(b).bit_count() for b in range(128)).items()))
    path_census()
