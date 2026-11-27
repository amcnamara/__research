"""Independent small checks of real face restriction, parity selection and dual counters."""

from functools import cache
from itertools import combinations, product
from math import prod
from random import Random


def face_in_two_dimensions(points):
    """Union of positive supports of minimal convex combinations giving zero."""
    def cross(a, b):
        return a[0] * b[1] - a[1] * b[0]

    face = {(0, 0)} & points
    for a, b in combinations(points, 2):
        if cross(a, b) == 0 and sum(x * y for x, y in zip(a, b)) < 0:
            face.update((a, b))
    for a, b, c in combinations(points, 3):
        weights = (cross(b, c), cross(c, a), cross(a, b))
        if min(weights) > 0 or max(weights) < 0:
            face.update((a, b, c))
    return face


def parity_coordinates(residuals):
    """Select independent columns of the matrix of realized residuals modulo two."""
    pivots = {}
    selected = []
    for j in range(len(residuals[0])):
        column = sum((v[j] % 2) << i for i, v in enumerate(residuals))
        while column:
            index = column.bit_length() - 1
            if index not in pivots:
                pivots[index] = column
                selected.append(j)
                break
            column ^= pivots[index]
    return selected


def marked_word_checks():
    rng = Random(20261127)
    checks = 0
    shrunk = 0
    for case in range(90):
        n = 5 + case % 3
        triples = [sum(1 << j for j in row) for row in combinations(range(n), 3)]
        rng.shuffle(triples)
        retained = []
        for row in triples:
            if len(retained) < 1 + case % 4 and all(
                sum((old >> j) & 1 for old in retained) < 2
                for j in range(n) if row & (1 << j)
            ):
                retained.append(row)
        omitted = [row for row in triples if row not in retained][:2]
        base = [word for word in range(1 << n)
                if all((word & row).bit_count() == 1 for row in retained)]
        for site, value in product(range(n), (0, 1)):
            words = [word for word in base if (word >> site) & 1 == value]
            residuals = {word: tuple((word & row).bit_count() - 1 for row in omitted)
                         for word in words}
            face = face_in_two_dimensions(set(residuals.values()))
            face_words = [word for word in words if residuals[word] in face]
            if face:
                # Check against all supporting normals on a small explicit integer grid.
                normals = [(a, b) for a, b in product(range(-3, 4), repeat=2)
                           if all(a*x + b*y >= 0 for x, y in residuals.values())]
                assert face == {(x, y) for x, y in residuals.values()
                                if all(a*x + b*y == 0 for a, b in normals)}
            truth = [word for word in words if residuals[word] == (0, 0)]
            found = []
            if face_words:
                basis = parity_coordinates([residuals[word] for word in face_words])
                shrunk += len(basis) < len(parity_coordinates(list(residuals.values())))
                owner_sets = [[1 << j for j in range(n) if omitted[i] & (1 << j)]
                              for i in basis]
                for owners in product(*owner_sets):
                    branch = [w for w in face_words if all(w & omitted[i] == owner
                              for i, owner in zip(basis, owners))]
                    if branch:
                        best = min(branch, key=lambda w: sum(residuals[w]))
                        if sum(residuals[best]) == 0:
                            assert best in truth
                            found.append(best)
            assert bool(found) == bool(truth)
            checks += 1
    assert shrunk
    return checks, shrunk


def separation_checks():
    for t in range(1, 6):
        raw = []
        face = []
        for h in (0, 1):
            for flags in product((0, 1), repeat=t):
                rail = tuple(h + 2 * bit - 1 for bit in flags)
                for caps in product(range(3), repeat=t):
                    raw.append(caps + rail)
                    if not any(caps):
                        face.append(caps + rail)
        assert len(parity_coordinates(raw)) == t + 1
        assert len(parity_coordinates(face)) == 1
        assert {v[t:] for v in face} >= set(product((-1, 1), repeat=t))
    return t


def dual_counter_check():
    n = 8
    cuts = [set(range(3)), set(range(5))]
    edges = list(combinations(range(n), 2))
    labels = {e: int(i in (1, 8, 17)) + 2 * int(i in (7, 16, 22))
              for i, e in enumerate(edges)}
    counter = {e: tuple(int((e[0] in s) != (e[1] in s)) for s in cuts) for e in edges}
    slack_edge = (0, 7)
    primary = {e: (1 << 83) * a + 179 * b + (e == slack_edge)
               for e, (a, b) in counter.items()}
    # The two omitted triples name three edges each; no matching has load above six.
    base = 7
    exponent = {e: labels[e].bit_count() + base * sum(counter[e]) for e in edges}
    variables = {e: i+2 for i, e in enumerate(edges)}

    def matchings(vertices):
        if not vertices:
            yield ()
            return
        a, *tail = vertices
        for b in tail:
            for rest in matchings([j for j in tail if j != b]):
                yield ((a, b),) + rest

    all_matchings = list(matchings(list(range(n))))
    minimum = min(sum(primary[e] for e in matching) for matching in all_matchings)
    truth = [0] * 4
    active_terms = 0
    for matching in all_matchings:
        optimal = sum(primary[e] for e in matching) == minimum
        assert optimal == (slack_edge not in matching and sum(sum(counter[e]) for e in matching) == 2)
        if optimal and sum(labels[e].bit_count() for e in matching) == 2:
            inversions = sum(a < c < b < d for (a, b), (c, d) in combinations(matching, 2))
            target = 0
            for e in matching:
                target ^= labels[e]
            truth[target] += (-1)**inversions * prod(variables[e] for e in matching)
            active_terms += 1

    @cache
    def signed_coefficient(vertices, level, character):
        if level < 0:
            return 0
        if not vertices:
            return int(level == 0)
        a, *tail = vertices
        total = 0
        for i, b in enumerate(tail):
            edge = (a, b)
            if edge != slack_edge:
                sign = (-1)**(i + (labels[edge] & character).bit_count())
                rest = tuple(j for j in tail if j != b)
                total += sign * variables[edge] * signed_coefficient(rest, level-exponent[edge], character)
        return total

    for target in range(4):
        signed_sum = sum((-1)**((target & u).bit_count()) *
                         signed_coefficient(tuple(range(n)), 2 + base*len(cuts), u)
                         for u in range(4))
        assert signed_sum == 4 * truth[target]
    assert active_terms
    return len(all_matchings), active_terms


if __name__ == "__main__":
    print("pinned two-row systems and strict parity-rank reductions", marked_word_checks())
    print("parameter separation through", separation_checks())
    print("perfect matchings and terms on the selected cost/load slice", dual_counter_check())
