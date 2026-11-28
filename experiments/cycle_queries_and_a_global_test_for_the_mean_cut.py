"""Exact fixed-scaffold likelihoods, hidden gauge moments and signed SDP bounds."""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def indicators(clauses):
    n = 1 + max(i for c in clauses for i in c)
    rows = [0] * (n + len(clauses))
    for c, scope in enumerate(clauses):
        for port, i in enumerate(scope):
            e = 1 << (3 * c + port)
            rows[i] |= e
            rows[n + c] |= e
    return n, rows


def transform(values):
    size = 1
    while size < len(values):
        for start in range(0, len(values), 2 * size):
            for offset in range(size):
                i = start + offset
                a, b = values[i], values[i + size]
                values[i], values[i + size] = a + b, a - b
        size *= 2
    return values


def planted_and_gauged(clauses):
    n, rows = indicators(clauses)
    m = len(clauses)
    cutwords = [0]
    for row in rows[:n]:
        cutwords += [w ^ row for w in cutwords]
    mass = [0] * (8 ** m)
    for local in product(range(1, 7), repeat=m):
        word = sum(v << (3 * c) for c, v in enumerate(local))
        for cut in cutwords:
            mass[word ^ cut] += 1
    total = sum(mass)
    moments = transform(mass.copy())
    even = [k for k in range(len(mass)) if all((r & k).bit_count() % 2 == 0 for r in rows)]
    for k, coeff in enumerate(moments):
        predicted = Fraction(-1, 3) ** (k.bit_count() // 2) if k in even else 0
        assert Fraction(coeff, total) == predicted

    # Two hidden switch orbits, differing on the first port of the first cycle.
    orbit = {0}
    for row in rows:
        orbit.update([k ^ row for k in orbit])
    diff = even[1] & -even[1]
    signed = [int(i in orbit) - int(i ^ diff in orbit) for i in range(len(mass))]
    coefficients = transform(signed)
    first = min(i.bit_count() for i, c in enumerate(coefficients) if c)
    assert first == min(k.bit_count() for k in even if k & diff)
    for k in even:
        if k & diff:
            assert {((w & k).bit_count() % 2) for w in orbit} == {0}
            assert {(((w ^ diff) & k).bit_count() % 2) for w in orbit} == {1}

    # Exact observation chi-square via marginal counts, including a whole cyclic set.
    rng = Random(41)
    masks = {rng.randrange(len(mass)) for _ in range(100)} | set(even)
    for mask in masks:
        cells = {}
        for w, value in enumerate(mass):
            cells[w & mask] = cells.get(w & mask, 0) + value
        chi = sum(Fraction(value ** 2 * (1 << mask.bit_count()), total ** 2)
                  for value in cells.values()) - 1
        pred = sum(Fraction(1, 3) ** k.bit_count() for k in even if k and k & mask == k)
        assert chi == pred
    return len(mass), len(masks), first


def quadratic_controls():
    rng = Random(11)
    n, m = 5, 2048
    all_scopes = list(combinations(range(n), 3))
    tests = []
    for plant in (False, True):
        rows = []
        for _ in range(m):
            scope = rng.choice(all_scopes)
            allowed = tuple(rng.choice((-1, 1)) for _ in scope)
            if plant and len(set(allowed)) == 1:
                allowed = (allowed[0], allowed[1], -allowed[2])
            rows.append((scope, allowed))
        matrix2 = [[0] * n for _ in range(n)]  # Twice the symmetric J.
        for scope, given in rows:
            for (i, a), (j, b) in combinations(zip(scope, given), 2):
                matrix2[i][j] += a * b
                matrix2[j][i] += a * b
        budget = Fraction(sum(abs(v) for row in matrix2 for v in row), 2)
        # Taking diagonal absolute row sums certifies PSD by diagonal dominance.
        best, minimum = -3 * m, m
        for x in product((-1, 1), repeat=n):
            failed = sum(len({x[i] * s for i, s in zip(scope, signs_)}) == 1
                         for scope, signs_ in rows)
            w = Fraction(sum(matrix2[i][j] * x[i] * x[j] for i, j in product(range(n), repeat=2)), 2)
            assert w == 4 * failed - m
            best, minimum = max(best, -w), min(minimum, failed)
        assert best <= budget
        assert (minimum == 0 and best == m) if plant else (budget < m // 2 and minimum >= m // 8)
        tests.append((int(budget), minimum))
    return tests


if __name__ == '__main__':
    for fixture in ([(0, 1, 2), (2, 3, 4), (4, 5, 0)],
                    [(0, 1, 2), (2, 3, 0), (1, 3, 4), (0, 4, 5)]):
        print('Signing moments, queried marginals, separating length:', *planted_and_gauged(fixture))
    print('Diagonal-dual bounds and exact minimum failures on 2048 clauses:', quadratic_controls())
