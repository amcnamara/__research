"""Exact finite controls for right-site Gram extraction in the folded Not-2 test."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def fold(word):
    polarity = word[0]
    return tuple(s * polarity for s in word), polarity


def full_test():
    # One shared two-answer question and two basic questions with three basic
    # right neighbors. Each map is functional and degree one in label space.
    base = ((0, 0, 0), (0, 1, 0), (0, 2, 1),
            (1, 0, 1), (1, 1, 0), (1, 2, 1))
    cube = list(product((-1, 1), repeat=4))
    atoms = Counter()
    y_balance, z_balance = Counter(), Counter()
    full = 0
    for q, r, flip in base:
        pi = tuple(2 * ((a // 2) ^ flip) + a % 2 for a in range(4))
        for x, y in product(cube, repeat=2):
            i, t = fold(x)
            z = tuple(-y[j] * x[a] for j, a in enumerate(pi))
            for mask in range(16):
                new_y, new_z = list(y), list(z)
                for j, a in enumerate(pi):
                    if mask & (1 << a):
                        new_y[j] = new_z[j] = x[a]
                j, ep = fold(new_y)
                k, et = fold(new_z)
                y_balance[q, i, r, j] += t
                z_balance[q, i, r, k] += t
                full += 1
                if j != k:
                    atoms[(q, i), t, r, j, k, ep * et] += 1
    assert not any(y_balance.values()) and not any(z_balance.values())
    return base, atoms, full, len(y_balance) + len(z_balance)


def check_axes(base, atoms):
    identity, models = 0, 0
    questions = range(3)
    for dictionary in product(range(2), repeat=3):
        # Choose both possible extra answers for the shared question.
        for shared in range(2):
            idx = [2 * b + shared for b in dictionary]
            poles = defaultdict(set)
            for color, t, r, j, k, sigma in atoms:
                if j[idx[r]] != sigma * k[idx[r]]:
                    poles[color, r].add(t)
            assert all(len(ts) == 1 for ts in poles.values())
            conflicts = {(r, r1) for r, r1 in combinations(questions, 2)
                         if any(poles[(q, i), r] and poles[(q, i), r1]
                                and poles[(q, i), r] != poles[(q, i), r1]
                                for q, i in {atom[0] for atom in atoms})}
            expected = {(r, r1) for q, r, f in base for q1, r1, f1 in base
                        if q == q1 and r < r1 and dictionary[r] ^ f != dictionary[r1] ^ f1}
            assert conflicts == expected
            for axes in product(questions, repeat=3):
                signs = defaultdict(set)
                for (color, r), ts in poles.items():
                    signs[color, axes[r]].update(ts)
                feasible = all(len(ts) <= 1 for ts in signs.values())
                assert feasible == all(axes[r] != axes[r1] for r, r1 in conflicts)
                models += 1
                if not feasible:
                    continue
                reflection = {key: next(iter(ts), 1) for key, ts in signs.items()}
                for (color, t, r, j, k, sigma), weight in atoms.items():
                    label = idx[r]
                    eigen = reflection.get((color, axes[r]), 1)
                    start, end = j[label], k[label]
                    residual = (eigen * start + t * sigma * end) ** 2
                    assert residual == 2 * t * eigen + 2 * sigma * start * end
                    identity += weight
    return models, identity


def check_two_cuts():
    # Four right directions with angles j*pi/4 (modulo antipodes). Reflection
    # i, at mirror angle i*pi/8, sends direction j to signed direction i-j.
    edges = []
    for i, j in product(range(4), repeat=2):
        lifted = (i - j) % 8
        k = lifted % 4
        if j != k:
            edges.append((i, j, k, 1 if lifted < 4 else -1))
    # Directions at (2l+1)*pi/8 sample exactly one point in each equal-length
    # hyperplane chamber; probability-zero ties do not contribute.
    patterns = [tuple(1 if (2 * l + 1 - 2 * j) % 16 in (0, 1, 2, 3, 13, 14, 15)
                      else -1 for j in range(4)) for l in range(8)]
    assert len(set(patterns)) == 8
    verified = 0
    for flips in [()] + [(r,) for r in range(len(edges))]:
        test = [(i, j, k, -s if t in flips else s) for t, (i, j, k, s) in enumerate(edges)]
        energy = Fraction(4 * len(flips), len(edges))
        bilinear, maximum_native = [], Fraction(0)
        for y, z in product(patterns, repeat=2):
            left = [sum(s * (y[j] * z[k] + y[k] * z[j]) for i, j, k, s in test if i == a)
                    for a in range(4)]
            a = [1 if val >= 0 else -1 for val in left]
            score = Fraction(sum(map(abs, left)), 2 * len(test))
            bilinear.append(score)
            half = [(v + w) // 2 for v, w in zip(y, z)]
            diff = [(v - w) // 2 for v, w in zip(y, z)]

            def native(word):
                return Fraction(sum(s * a[i] * word[j] * word[k] for i, j, k, s in test), len(test))

            assert score == native(half) - native(diff)
            maximum_native = max(maximum_native, max(abs(native(x)) for x in product((-1, 1), repeat=4)))
            verified += 1
        mean = sum(bilinear) / len(bilinear)
        # For d=2 the theoretical mean is (4/pi^2)(1-pi*energy/4).
        # 3.14159 < pi < 3.14160; use a rational upper bound on the claim.
        pi_lo = Fraction(314159, 100000)
        assert mean >= 4 / pi_lo ** 2 * (1 - pi_lo * energy / 4)
        assert maximum_native >= max(bilinear) / 2
    return verified


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def distance(a, b, sign):
    return sum((x - sign * y) ** 2 for x, y in zip(a, b))


def check_projection():
    f = Fraction
    zero, one = f(0), f(1)
    # Unit vectors, normalized planar projections, and projected lengths.
    vectors = [((one, zero, zero), (one, zero), one),
               ((zero, one, zero), (zero, one), one),
               ((zero, zero, one), (one, zero), zero),
               ((f(3, 5), f(4, 5), zero), (f(3, 5), f(4, 5)), one),
               ((f(3, 5), zero, f(4, 5)), (one, zero), f(3, 5)),
               ((zero, f(-4, 5), f(3, 5)), (zero, -one), f(4, 5))]
    count = 0
    for a, c in ((f(3, 5), f(4, 5)), (f(-5, 13), f(12, 13)), (zero, one)):
        for axis_sign in (-1, 1):
            def reflect(v):
                x, y, z = v
                return (a * x + c * z, axis_sign * y, c * x - a * z)

            def dilate(v):
                x, y, x2, y2 = v
                return (a * x + c * x2, axis_sign * y, c * x - a * x2, -axis_sign * y2)

            for (v, u, proj_v), (w, t, proj_w), sign in product(vectors, vectors, (-1, 1)):
                v2, w2 = u + (zero, zero), t + (zero, zero)
                assert dilate(dilate(v2)) == v2
                eps = distance(reflect(v), w, sign)
                eps2 = distance(dilate(v2), w2, sign)
                assert eps2 == distance(reflect(u + (zero,)), t + (zero,), sign)
                tail = 1 - (proj_v ** 2 + proj_w ** 2) / 2
                excess = eps2 - eps - 8 * tail
                assert excess <= 0 or excess ** 2 <= 32 * eps * tail
                # Rank-one column test: h=+-x axis. Include both endpoint
                # orientations; a zero projection always gets sign +1.
                th = reflect((one, zero, zero))
                value = sum(sign * h * dot(th, row) *
                            (1 if h * col[0] >= 0 else -1)
                            for h in (-1, 1) for row, col in ((v, w), (w, v))) / 4
                mass = (abs(v[0]) + abs(w[0])) / 2
                assert value >= mass or (mass - value) ** 2 <= eps
                count += 1
    return count


if __name__ == "__main__":
    base, atoms, full, symmetry = full_test()
    models, identities = check_axes(base, atoms)
    cuts = check_two_cuts()
    projected = check_projection()
    print(f"{full:,} full folded-test outcomes, {symmetry:,} balanced marginal bins")
    print(f"{models} conflict/axis assignments, {identities:,} weighted transport identities")
    print(f"{cuts} exact two-cut polarizations, with zero or one corrupted edge")
    print(f"{projected} exact dilations, energy bounds and one-sided SDP comparisons")
