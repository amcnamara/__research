"""Exact Boolean controls and deterministic numerical controls for the clause-energy proof."""

from fractions import Fraction
from itertools import combinations, product
from math import asin, ceil, exp, log2, pi, sqrt
from random import Random


def cube(n):
    return product((-1, 1), repeat=n)


def energy(clauses, word):
    unary = pairs = triples = failed = parity = 0
    for sites, corner in clauses:
        a, b, c = [f * word[i] for i, f in zip(sites, corner)]
        unary += a + b + c
        pairs += a * b + b * c + c * a
        triples += a * b * c
        failed += int((a, b, c) == (1, 1, 1))
        parity += int(a * b * c == 1)
    return unary, pairs, triples, failed, parity


def condition_loss(clauses, means):
    return sum((1 + f[0] * means[i]) * (1 + f[1] * means[j]) * (1 + f[2] * means[k])
               for (i, j, k), f in clauses) / Fraction(8)


def filtered_word(clauses, y):
    options = [[Fraction(p) * s for s in y] for p in (Fraction(1, 2), -1)]
    means = min(options, key=lambda a: condition_loss(clauses, a))
    for i in range(len(y)):
        values = []
        for v in (-1, 1):
            means[i] = v
            values.append(condition_loss(clauses, means))
        means[i] = -1 if values[0] <= values[1] else 1
    return tuple(means)


def algebra_controls():
    weights = ((Fraction(8, 9), Fraction(1, 2)), (Fraction(1, 9), -1))
    assert [sum(w * p**d for w, p in weights) for d in (1, 2, 3)] == [
        Fraction(1, 3), Fraction(1, 3), 0]
    cases = 0
    for corner in cube(3):
        clauses = [((0, 1, 2), corner)]
        for y in cube(3):
            u, q, t, v, e = energy(clauses, y)
            assert 8 * v == 1 + u + q + t and t == 2 * e - 1
            if not v:
                assert u + q == -2 * e
            mixed = sum(w * condition_loss(clauses, [p * z for z in y]) for w, p in weights)
            assert mixed == Fraction(1, 8) + Fraction(u + q, 24)
            cases += 1

    rng = Random(21)
    scopes = list(combinations(range(7), 3))
    for _ in range(9):
        clauses = [(rng.choice(scopes), tuple(rng.choice((-1, 1)) for _ in range(3)))
                   for _ in range(13)]
        for y in cube(7):
            u, q, t, v, e = energy(clauses, y)
            assert 8 * v == len(clauses) + u + q + t and t == 2 * e - len(clauses)
            assert v <= e
            if not v:
                assert u + q == -2 * e
        for _ in range(8):
            y = tuple(rng.choice((-1, 1)) for _ in range(7))
            u, q = energy(clauses, y)[:2]
            result = filtered_word(clauses, y)
            assert 24 * energy(clauses, result)[3] <= 3 * len(clauses) + u + q

    fixed = [((0, 1, 2), f) for f in cube(3) if f[0] * f[1] * f[2] == 1]
    assert sum(energy(fixed, w)[3] == 0 for w in cube(3)) == 4
    assert all(energy(fixed, w)[4] == 0 for w in cube(3) if energy(fixed, w)[3] == 0)
    return cases


def numerical_controls():
    for i in range(-500, 501):
        x = i / 1000
        assert abs(asin(x) - x) <= abs(x)**3 / 3 + 1e-15
    points = [i / 12 for i in range(-120, 121)]
    weights = [exp(-x*x / 2) / (12 * sqrt(2 * pi)) for x in points]
    assert abs(sum(weights) - 1) < 1e-12

    count = 0
    for radius in (2.5, 4.0, 6.0):
        clip = lambda z: min(radius, max(-radius, z))
        for rho in (-1, -.9, -.5, -.1, 0, .2, .7, 1):
            sigma = sqrt(1 - rho*rho)
            mean = sum(p * clip(x) * sum(q * clip(rho*x + sigma*y)
                                        for y, q in zip(points, weights))
                       for x, p in zip(points, weights))
            assert abs(mean - rho) <= 4 * exp(-radius**2 / 8) + 1e-6
            count += 1
    return count


def constructive_control():
    word = (1, -1, 1, 1, -1, -1)
    clauses = []
    for s in combinations(range(len(word)), 3):
        for flipped in combinations(range(3), 2):
            clauses.append((s, tuple(-word[i] if j in flipped else word[i]
                                     for j, i in enumerate(s))))
    m = len(clauses)
    assert energy(clauses, word)[3:] == (0, m)
    # The Gram is feasible, two dimensional and has a nonintegral off-diagonal.
    spins = (1,) + word
    vectors = [(Fraction(12 * w, 13), Fraction(5 * (-1)**i, 13))
               for i, w in enumerate(spins)]
    J = {}
    for sites, f in clauses:
        for i, a in zip(sites, f):
            J[0, i+1] = J.get((0, i+1), 0) + a
        for i, j in combinations(range(3), 2):
            edge = (sites[i]+1, sites[j]+1)
            J[edge] = J.get(edge, 0) + f[i] * f[j]
    eta = Fraction(1, 2)
    obj = sum(w * sum(x*y for x, y in zip(vectors[i], vectors[j]))
              for (i, j), w in J.items())
    assert obj <= -7 * eta * m / 4
    k = ceil(log2(48 / eta))
    # Use a rational radius slightly above the theoretical one for this small
    # test. Exhaust the two-dimensional projection grid to obtain explicit means.
    radius = ceil(sqrt(8 * k))
    choices = range(-radius, radius + 1)

    def means(a, b):
        return [max(-1, min(1, (a*x + b*y) / radius)) for x, y in vectors]

    def cost(z):
        return sum(w * z[i] * z[j] for (i, j), w in J.items())

    best = min((means(a, b) for a in choices for b in choices), key=cost)
    for i in range(len(best)):
        choices = []
        for s in (-1, 1):
            best[i] = s
            choices.append(cost(best))
        best[i] = -1 if choices[0] <= choices[1] else 1
    y = tuple(best[0] * s for s in best[1:])
    assert cost(best) == sum(energy(clauses, y)[:2])
    result = filtered_word(clauses, y)
    v = energy(clauses, result)[3]
    assert Fraction(v, m) <= Fraction(1, 8) - eta / (192 * k)
    return v, m


if __name__ == "__main__":
    local = algebra_controls()
    pairs = numerical_controls()
    violations, size = constructive_control()
    print(f"{local} clause/word identities; 1152 formula/word checks; 72 exact filters; "
          f"1001 arcsine and {pairs} clipped-pair checks; "
          f"feasible rank-two rounding returned {violations}/{size} raw violations")
