"""Finite controls for signed triangle tables and coupling across cut separators."""

from itertools import combinations, product
from math import prod


def check_native_table():
    # On the same three old bits these eight clauses exclude every old word.
    # Site 3 is the common reference.
    signs = list(product((1, -1), repeat=3))
    n = 4 + len(signs) + 2
    d = [[0 if i == j else 2 for j in range(n)] for i in range(n)]  # units of 1/4
    checks = []
    for k, literal in enumerate(signs, 4):
        for old, sign in enumerate(literal):
            value = (3, 3, 1)[old]
            d[k][old] = d[old][k] = value if sign == 1 else 4 - value
        d[k][3] = d[3][k] = 1
        checks += [((0, literal[0]), (1, literal[1]), (k, 1)),
                   ((k, -1), (2, literal[2]), (3, 1))]
    checks += [((3, 1), (3, -1), (n - 1, s)) for s in (1, -1)]
    for triple in checks:
        distances = [d[i][j] if s == t else 4 - d[i][j]
                     for (i, s), (j, t) in combinations(triple, 2)]
        assert sum(distances) == 8
    triangles = 0
    for i, j, k in combinations(range(n), 3):
        a, b, c = d[i][j], d[i][k], d[j][k]
        assert 2 * max(a, b, c) <= a + b + c <= 8
        triangles += 1
    assert all(sum(all(x * sign == 1 for x, sign in zip(word, literal))
                   for literal in signs) == 1 for word in product((1, -1), repeat=3))
    return triangles


def check_gram():
    triples = [(0, 1, 2), (2, 3, 4), (4, 5, 6), (4, 7, 8)]
    ref = 9
    gram_checks = 0
    for pattern in range(8):
        signs = [tuple((-1) ** ((pattern + i) >> j & 1) for j in range(3))
                 for i in range(len(triples))]
        old_vectors = [tuple(2 * (j == v) for j in range(ref + 1)) for v in range(ref + 1)]
        helpers = []
        for scope, polarities in zip(triples, signs):
            coeff = [0] * (ref + 1)
            for j, site in enumerate(scope):
                coeff[site] = (-1 if j < 2 else 1) * polarities[j]
            coeff[ref] = 1
            helpers.append(tuple(coeff))
        for mask in range(1 << len(triples)):
            selected = [i for i in range(len(triples)) if mask >> i & 1]
            vectors = old_vectors + [helpers[i] for i in selected]
            atoms = []
            for old in product((1, -1), repeat=ref + 1):
                values = []
                for i in selected:
                    a, b, c = (s * old[j] for s, j in zip(signs[i], triples[i]))
                    if a * b * c * old[ref] != -1:
                        break
                    doubled = -a - b + c + old[ref]
                    assert abs(doubled) == 2
                    value = doubled // 2
                    assert not (a == b == value or -value == c == old[ref])
                    values.append(value)
                else:
                    atoms.append(old + tuple(values))
            assert len(atoms) == 2 ** (ref + 1 - len(selected))
            for i, j in combinations(range(len(vectors)), 2):
                inner = sum(a * b for a, b in zip(vectors[i], vectors[j]))
                assert 4 * sum(x[i] * x[j] for x in atoms) == len(atoms) * inner
                gram_checks += 1
    return gram_checks


def check_transport():
    words = [(1,) + tail for tail in product((1, -1), repeat=3)]
    count = 0
    for costs in product((0, 2, 3), repeat=4):
        for variation in (-3, 0, 2):
            left = {w: 9 + variation * prod(w) for w in words}
            right = {w: 9 for w in words}
            assert all(sum((left[w] - right[w]) * w[i] * w[j] for w in words) == 0
                       for i, j in combinations(range(4), 2))
            price = 0
            cheapest = costs.index(min(costs))
            for w in words:
                if left[w] <= right[w]:
                    continue
                v = tuple(s * (-1 if i == cheapest else 1) for i, s in enumerate(w))
                target = tuple(s * v[0] for s in v)
                assert right[target] - left[target] == left[w] - right[w]
                distance = min(sum(c for c, a, b in zip(costs, w, target) if a != flip*b)
                               for flip in (1, -1))
                price += distance * (left[w] - right[w])
            qdiff = sum((left[w] - right[w]) * prod(w) for w in words)
            assert 2 * price == min(costs) * abs(qdiff)
            count += 1
    return count


def check_centroids():
    # An asymmetric tree with loads at internal bags as well as at leaves.
    edges = [(0, 1), (0, 2), (1, 3), (1, 4)]
    sides = [{1, 3, 4}, {2}, {3}, {4}]
    count = 0
    for weights in product((0, 1, 3), repeat=5):
        total = sum(weights)
        masses = [sum(weights[j] for j in side) for side in sides]
        center = next(v for v in range(5)
                      if all((total-mass if v in side else mass) <= total / 2
                             for side, mass in zip(sides, masses)))
        for signs in product((1, -1), repeat=5):
            actual = sum(w for i, w in enumerate(weights) if signs[i] != signs[center])
            charged = sum(min(mass, total-mass) for mass, (i, j) in zip(masses, edges)
                          if signs[i] != signs[j])
            assert actual <= charged
            count += 1
    return count


if __name__ == "__main__":
    print("metric triangles, Gram comparisons, quartet transports, centroid charges:",
          check_native_table(), check_gram(), check_transport(), check_centroids())
