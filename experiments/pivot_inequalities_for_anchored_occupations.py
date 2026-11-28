"""Check quadratic scores, principal-minor residuals and the guarded contextual table."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from contextual_occupation_projectors import (
    BITS3, I4, PROJ_SCALE, joint_projector, native_fixture, scale, square_contexts,
)


def score(values, edges):
    return sum(values) - sum(values[i] * values[j] for i, j in edges)


def bit_probability(value):
    return value**2 / (value**2 + (1 - value)**2)


def predicted_rounding():
    # A genuine distribution over independent records for a three-row NAE source.
    rows = [(1, 2, 3), (-1, 3, 4), (2, -3, 4)]
    vertices = []
    for row in rows:
        for bits in BITS3:
            if len({bit ^ (v < 0) for bit, v in zip(bits, row)}) > 1:
                vertices.append(dict(zip(map(abs, row), bits)))
    edges = [(i, j) for i, j in combinations(range(len(vertices)), 2)
             if any(vertices[i][v] != vertices[j][v] for v in vertices[i].keys() & vertices[j].keys())]
    weights = [max(1, sum(i in e for e in edges) - 1) for i in range(len(vertices))]
    words = [tuple(int(all(bits[v-1] == z for v, z in a.items())) for a in vertices)
             for bits in product((0, 1), repeat=4)]
    weights_of_words = [F(1 + (j % 3), 31) for j in range(16)]
    assert sum(weights_of_words) == 1
    checks = 0
    for pivot in range(len(vertices)):
        p = [sum(mass * word[v] for mass, word in zip(weights_of_words, words)) for v in range(len(vertices))]
        q = [sum(mass * word[v] * word[pivot] for mass, word in zip(weights_of_words, words))
             for v in range(len(vertices))]
        conditional = [[(p[i] - q[i]) / (1 - p[pivot]) for i in range(len(vertices))],
                       [q[i] / p[pivot] for i in range(len(vertices))]]
        attained = []
        for row in conditional:
            trial = [bit_probability(u) for u in row]
            before = score(trial, edges)
            for i in range(len(vertices)):
                neighbors = sum(trial[a if i == b else b] for a, b in edges if i in (a, b))
                trial[i] = int(neighbors < 1)
            assert score(trial, edges) >= before
            attained.append(before)
        error = sum(w * sum(c * (x - z)**2 for x, z, c in zip(word, conditional[word[pivot]], weights))
                    for w, word in zip(weights_of_words, words))
        assert sum(w * score(word, edges) for w, word in zip(weights_of_words, words)) <= max(attained) + 2 * error
        checks += 1
    return checks


def determinant(matrix):
    if not matrix:
        return F(1)
    return sum((-1)**j * a * determinant([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, a in enumerate(matrix[0]))


def volume_identities():
    checks = 0
    for shift in range(5):
        rows = [[F((i * j + i**2 + j + shift) % 7 - 3) for j in range(4)] for i in range(6)]
        gram = [[sum(a*b for a,b in zip(u,v)) for v in rows] for u in rows]
        minors = {s:determinant([[gram[i][j] for j in s] for i in s])
                  for k in range(5) for s in combinations(range(6), k)}
        for k in range(4):
            total = F(0)
            for cur in combinations(range(6), k):
                if not minors[cur]:
                    continue
                total += sum(minors[tuple(sorted(cur+(v,)))] for v in range(6) if v not in cur)
            assert total == (k+1) * sum(minors[s] for s in combinations(range(6), k+1))
            checks += 1
    return checks


def pivot_coordinates(vectors):
    # Store each echelon row together with its coefficients on the unmodified pivots.
    echelon = []
    coordinates = []
    for original in vectors:
        v = list(map(F, original))
        coeffs = [F(0)] * len(echelon)
        for col, row, source in echelon:
            a = v[col]
            v = [b - a*c for b, c in zip(v, row)]
            for j, x in enumerate(source):
                coeffs[j] += a*x
        pivot = next((j for j, x in enumerate(v) if x), None)
        if pivot is None:
            coordinates.append(coeffs)
        else:
            denom = v[pivot]
            echelon.append((pivot, [x / denom for x in v], [-x / denom for x in coeffs] + [1 / denom]))
            coordinates.append([F(0)] * len(coeffs) + [F(1)])
    return [c + [F(0)] * (len(echelon) - len(c)) for c in coordinates], len(echelon)


def guarded_table():
    observables, clauses, _ = native_fixture(square_contexts())
    counts = Counter()
    for row in clauses:
        ops = tuple(observables[abs(v)] for v in row)
        for bits in BITS3:
            if len({b ^ (v < 0) for b, v in zip(bits, row)}) > 1:
                counts[joint_projector(ops, bits)] += 1
    # The guarded tracial Gram lies in the span of these symmetric integer matrices.
    # A normalized linear functional takes the first vector to one.
    ids = list(counts)
    coords, rank = pivot_coordinates([scale(PROJ_SCALE, I4)] + ids)
    minimum = None
    for tail in product((0, 1), repeat=rank-1):
        pattern = (1, *tail)
        defect = F(0)
        for matrix, line in zip(ids, coords[1:]):
            t = sum(a*b for a, b in zip(line, pattern))
            defect += counts[matrix] * min(t**2, (1-t)**2)
        minimum = defect if minimum is None else min(minimum, defect)
    # On this finite compiled input the optimum native violation count is one.
    assert minimum >= F(1, 24)
    return len(clauses), len(ids), rank-1, 2**(rank-1), minimum


if __name__ == "__main__":
    print("Genuine anchored quadratic rounding and volume identities:", predicted_rounding(), volume_identities())
    print("Guarded rows, projector types, centered rank, pivot fillings, minimum Boolean defect:",
          *guarded_table())
