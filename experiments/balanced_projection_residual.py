"""Exact finite controls for the balanced clause projections and threshold relaxation."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


WORDS = tuple(product((0, 1), repeat=3))
LABELS = tuple(word for word in WORDS if any(word)
               for _ in range(2 if sum(word) == 1 else 1))


def distance(first, second):
    return sum(x != y for x, y in zip(first, second))


def check_clause_projections():
    expected = {0: 16, 1: 30, 2: 42, 3: 12}
    for signs in WORDS:
        projections = [tuple(x ^ s for x, s in zip(label, signs)) for label in LABELS]
        for assignment in WORDS:
            assert min(distance(label, assignment) for label in projections) == (assignment == signs)
        histogram = Counter(min(distance(left, bits) + distance(right, bits) for bits in WORDS)
                            for left, right in product(projections, repeat=2))
        assert histogram == expected
    print("64 fixed-assignment minima, 800 paired labels; failure histogram per sign", expected)


def check_partitions():
    indices = frozenset(range(len(LABELS)))
    coordinate_halves = []
    for coordinate in range(3):
        ones = frozenset(i for i, label in enumerate(LABELS) if label[coordinate])
        assert len(ones) == 5
        coordinate_halves.append(ones if 0 in ones else indices - ones)
    hits = Counter(coordinate_halves.count(frozenset((0, *others)))
                   for others in combinations(sorted(indices - {0}), 4))
    assert hits == {0: 123, 1: 3}
    print("126 balanced partitions up to complement; 3 realize one coordinate, 123 realize none")


def thresholds(point):
    return tuple(int(value >= threshold) for value in point for threshold in (1, 2))


def check_hulls():
    points = tuple(product(range(3), repeat=2))
    encoded = {point: thresholds(point) for point in points}
    bit_pairs = tuple(combinations(range(4), 2))
    exact = 0
    for mask in range(1 << len(points)):
        relation = {point for i, point in enumerate(points) if mask & (1 << i)}
        # Forbid each two-bit pattern absent from every encoded allowed pair.
        supported = {(i, j, encoded[p][i], encoded[p][j])
                     for p in relation for i, j in bit_pairs}
        hull = {p for p in points
                if all((i, j, encoded[p][i], encoded[p][j]) in supported for i, j in bit_pairs)}
        closure = relation.copy()
        while True:
            medians = {tuple(sorted(values)[1] for values in zip(*triple))
                       for triple in combinations_with_replacement(closure, 3)}
            if medians <= closure:
                break
            closure.update(medians)
        assert hull == closure
        exact += hull == relation
    print(f"512 ternary binary relations; 2-CNF hull equals median closure for all, {exact} exact")


if __name__ == "__main__":
    check_clause_projections()
    check_partitions()
    check_hulls()
