"""Finite controls for parametric signed-incidence balances and their rounding."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import acos, cos, pi, sin, sqrt
from random import Random


def span_kernel(matrix, columns):
    mat = [[F(row[i]) for i in columns] for row in matrix]
    width = len(columns)
    pivots = []
    for j in range(width):
        k = len(pivots)
        i = next((i for i in range(k, len(mat)) if mat[i][j]), None)
        if i is None:
            continue
        mat[i], mat[k] = mat[k], mat[i]
        divisor = mat[k][j]
        mat[k] = [x / divisor for x in mat[k]]
        for i, row in enumerate(mat):
            if i != k and row[j]:
                mat[i] = [x - row[j] * y for x, y in zip(row, mat[k])]
        pivots.append(j)
    basis = []
    for j in sorted(set(range(width)) - set(pivots)):
        v = [F(0)] * width
        v[j] = 1
        for k, i in enumerate(pivots):
            v[i] = -mat[k][j]
        basis.append(v)
    return basis


def full_support(basis):
    if not basis or any(all(not z for z in coord) for coord in zip(*basis)):
        return None
    for t in range(1, len(basis[0]) * len(basis) + 2):
        v = [sum(a * t ** j for j, a in enumerate(c)) for c in zip(*basis)]
        if all(v):
            return v
    raise AssertionError('basis combination exhausted its root bound')


def sites(row):
    return {abs(lit) - 1 for lit in row}


def loss(clauses, spins):
    return sum(len({spins[abs(lit) - 1] * (1 if lit > 0 else -1) for lit in row}) == 1
               for row in clauses)


def all_word_loss(clauses):
    variables = sorted(set().union(*(sites(row) for row in clauses)))
    return min(loss(clauses, dict(zip(variables, word))) for word in product((-1, 1), repeat=len(variables)))


def incidence(n, clauses, weights):
    mat = [[0] * n for _ in clauses]
    for entries, row in zip(mat, clauses):
        for lit, a in zip(row, weights):
            entries[abs(lit) - 1] = a if lit > 0 else -a
    return mat


def peeling_controls():
    rng = Random(7863)
    results = set()
    transitions = 0
    for trial in range(40):
        n = 5
        clauses = []
        for _ in range(2 + trial % 6):
            clauses.append(tuple(i * rng.choice((-1, 1)) for i in rng.sample(range(1, n + 1), 3)))
        if trial == 0:
            clauses = [(1, 2, 3), (1, -2, 3), (1, 2, -3), (1, -2, -3), (3, 4, 5)]
        @cache
        def terminals(indices):
            nonlocal transitions
            rows = [clauses[c] for c in indices]
            variables = sorted(set().union(*(sites(row) for row in rows)))
            children = set()
            for weights in [(1, 1, 1), (2, 1, 1)]:
                matrix = incidence(n, rows, weights)
                for size in range(1, len(variables) + 1):
                    for chosen in combinations(variables, size):
                        v = full_support(span_kernel(matrix, chosen))
                        if v is None:
                            continue
                        assigned = {i: 1 if a > 0 else -1 for i, a in zip(chosen, v)}
                        remaining = tuple(c for c in indices if sites(clauses[c]).isdisjoint(chosen))
                        touched = [clauses[c] for c in indices if c not in remaining]
                        assert all({assigned[abs(lit) - 1] * (1 if lit > 0 else -1) for lit in row
                                    if abs(lit) - 1 in assigned} == {-1, 1} for row in touched)
                        left = set(variables) - set(chosen)
                        for bits in product((-1, 1), repeat=len(left)):
                            rest = dict(zip(sorted(left), bits))
                            assert loss(rows, assigned | rest) == loss([clauses[c] for c in remaining], rest)
                        children.update(terminals(remaining))
                        transitions += 1
            return frozenset(children or [indices])
        residuals = terminals(tuple(range(len(clauses))))
        assert len(residuals) == 1
        final, = residuals
        reduced = [clauses[i] for i in final]
        assert all_word_loss(reduced) == all_word_loss(clauses)
        results.add((bool(reduced), len(reduced) < len(clauses)))
    assert (True, True) in results and (False, True) in results and (True, False) in results
    return transitions


def determinant(mat):
    a = [[F(x) for x in row] for row in mat]
    det = F(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if i != pivot:
            a[i], a[pivot] = a[pivot], a[i]
            det = -det
        det *= a[i][i]
        for j in range(i + 1, len(a)):
            if a[j][i]:
                ratio = a[j][i] / a[i][i]
                a[j] = [u - ratio * v for u, v in zip(a[j], a[i])]
    return det


def cycle_clauses(n):
    rows = []
    for i in range(n):
        left = ((i - 1) % n + 1) * (-1 if i == 0 else 1)
        right = ((i + 1) % n + 1) * (-1 if i == n - 1 else 1)
        rows.append((-(i + 1), left, right))
    return rows


def cycle_controls():
    checks = 0
    for n in (4, 8, 16):
        # At n+1 arguments this proves the full degree-n polynomial identity.
        for t in range(-2, n - 1):
            value = t
            for _ in range(n.bit_length() - 2):
                value = value ** 2 - 2
            assert determinant(incidence(n, cycle_clauses(n), (t, 1, 1))) == value ** 2
            if t > 0:
                assert value != 0
            checks += 1
    return checks


def damaged_cycle():
    cases = 0
    for n in (4, 8, 16, 32, 64):
        old = cycle_clauses(n)
        rows = old + [(-center, left, right) for center, left, right in old[:2]]
        word = [-1] + [1] * (n - 1)
        assert loss(rows, word) == 0
        t = 2 * cos(pi / n)
        unit = [(cos(i * pi / n), sin(i * pi / n)) for i in range(n)]
        total = 0
        for row in incidence(n, rows, (t, 1, 1)):
            residual = [sum(a * u[j] / t for a, u in zip(row, unit)) for j in range(2)]
            total += dot(residual, residual)
        assert abs(total - 8) < 1e-10
        for weight in (F(1, 2), 1, 2):
            assert not span_kernel(incidence(n, rows, (weight, 1, 1)), range(n))
        cases += 1
    return cases


def dense_lift_control():
    rng = Random(822)
    base = cycle_clauses(4)
    clones = 17
    gauge = [rng.choice((-1, 1)) for _ in range(4 * clones)]
    # Coordinates in the basis 1,sqrt(2), scaled to the chosen gauge.
    values = [(2, 0), (0, 3), (4, 0), (0, 1)]
    rows = []
    seen_pairs = set()
    for index in range(160):
        template = base[index % 4]
        for _ in range(10000):
            ids = [(abs(lit) - 1) * clones + rng.randrange(clones) for lit in template]
            pairs = set(combinations(sorted(ids), 2))
            if not pairs.intersection(seen_pairs):
                break
        else:
            raise AssertionError('could not place a proper linear triple')
        seen_pairs.update(pairs)
        row_flip = rng.choice((-1, 1))
        raw = tuple((i + 1) * (1 if lit > 0 else -1) * row_flip * gauge[i] for i, lit in zip(ids, template))
        terms = []
        for k, (lit, site) in enumerate(zip(raw, ids)):
            a, b = values[site // clones]
            if k == 0:
                a, b = 2 * b, a
            sign = (1 if lit > 0 else -1) * gauge[site]
            terms.append((a * sign, b * sign))
        assert tuple(map(sum, zip(*terms))) == (0, 0)
        rows.append(raw)
    assert loss(rows, gauge) == 0
    return len(rows)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def check_rounding():
    rng = Random(727)
    count = 0
    for _ in range(4000):
        rows = []
        while len(rows) < 3:
            u = tuple(rng.randrange(-3, 4) for _ in range(3))
            if any(u):
                rows.append(u)
        weights = [rng.randrange(1, 5) for _ in rows]
        denom = max(weights)
        residual = [sum(w * v[i] for v, w in zip(rows, weights)) for i in range(3)]
        bound = sqrt(dot(residual, residual)) / denom
        angles = []
        for u, v in combinations(rows, 2):
            cosine = dot(u, v) / sqrt(dot(u, u) * dot(v, v))
            angles.append(acos(max(-1, min(1, cosine))))
        fail_probability = 1 - sum(angles) / (2 * pi)
        assert fail_probability <= bound + 1e-8
        if bound < 1:
            count += 1
    assert count > 20
    return count


def common_port_floor():
    rng = Random(455)
    n = 8
    spins = [(-1) ** i for i in range(n)]
    rows = []
    for i in range(n):
        for direction in (-1, 1):
            row = (i + 1, (i + 1) % n + 1, direction * ((i + 2) % n + 1))
            rows.extend(row[k:] + row[:k] for k in range(3))
    assert loss(rows, spins) == 0
    for weights in product(range(1, 4), repeat=3):
        mat = incidence(n, rows, weights)
        assert not span_kernel(mat, range(n))
        vectors = [tuple(rng.randrange(1, 4) * rng.choice((-1, 1)) for _ in range(3)) for _ in range(n)]
        total = 0
        for row in mat:
            residual = [sum(a * u[j] for a, u in zip(row, vectors)) for j in range(3)]
            total += dot(residual, residual)
        assert 3 * total >= len(rows) * sum(a ** 2 for a in weights)
    return len(rows)


if __name__ == '__main__':
    print(f'{peeling_controls()} legal removals with exact extension and unique residual')
    print(f'{cycle_controls()} rational determinant evaluations, {dense_lift_control()} switched lifted rows at sqrt(2)')
    print(f'{damaged_cycle()} satisfiable rigid cycles with planar squared residual exactly eight within numerical precision')
    print(f'4,000 Gaussian triples with {check_rounding()} subunit residuals, {common_port_floor()} rotated obstruction rows')
