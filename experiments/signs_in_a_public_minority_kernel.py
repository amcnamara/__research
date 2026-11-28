"""Exact checks of four-face minority shifts and homogeneous sign charts."""

from fractions import Fraction
from itertools import combinations, product


SIGNS = (-1, 1)


def signature(literals, word):
    return tuple(sign * word[i] for i, sign in literals)


def fails(values):
    return len(set(values)) == 1


def matrix_product_rows(rows):
    return [[sum(x * y for x, y in zip(a, b)) for b in rows] for a in rows]


def verify_instance(n, source):
    cells = [row + ((n + c, 1),) for c, row in enumerate(source)]
    faces = [face for cell in cells for face in combinations(cell, 3)]
    size = n + len(source)
    profile = [0] * size
    comparison = [[0] * size for _ in range(size)]
    for face in faces:
        for i, sign in face:
            profile[i] += 1
        for (i, x), (j, y) in combinations(face, 2):
            comparison[i][j] += x * y
            comparison[j][i] += x * y
    assert all(d % 3 == 0 for d in profile)
    profile = [d // 3 for d in profile]
    assert sum(profile) == len(faces)
    rows = [[dict(cell).get(i, 0) for i in range(size)] for cell in cells]
    square = matrix_product_rows(list(zip(*rows)))
    for i in range(size):
        for j in range(size):
            assert comparison[i][j] + 2 * (i == j) * profile[i] == 2 * square[i][j]
    full = matrix_product_rows(rows)
    old = matrix_product_rows([row[:n] for row in rows])
    assert all(full[i][j] == old[i][j] + (i == j)
               for i in range(len(rows)) for j in range(len(rows)))
    optimum = len(source)
    perfect = 0
    for original in product(SIGNS, repeat=n):
        old_loss = sum(fails(signature(row, original)) for row in source)
        # Distinct private sites allow independent two-value minimization.
        completion = []
        best = 0
        for row in source:
            front = signature(row, original)
            alternatives = []
            for private in SIGNS:
                values = front + (private,)
                cost = sum(fails(face) for face in combinations(values, 3))
                assert 4 * cost == sum(values)**2
                alternatives.append((cost, private))
            cost, private = min(alternatives)
            assert cost == fails(front)
            best += cost
            completion.append(private)
        assert best == old_loss
        optimum = min(optimum, best)
        if old_loss == 0:
            perfect += 1
            word = original + tuple(completion)
            counts = [0] * size
            for face in faces:
                values = signature(face, word)
                assert not fails(values)
                for (i, sign), v in zip(face, values):
                    if values.count(v) == 1:
                        counts[i] += 1
            assert counts == profile
            assert all(sum(a * b for a, b in zip(row, word)) == 0 for row in rows)
    return optimum, perfect


def parity_closure(words, width):
    if not words:
        return set()
    equalities = [(i, j, words[0][i]*words[0][j]) for i, j in combinations(range(width), 2)
                  if len({x[i]*x[j] for x in words}) == 1]
    return {x for x in product(SIGNS, repeat=width)
            if all(x[i]*x[j] == s for i, j, s in equalities)}


def verify_charts():
    coeff = [Fraction(k, 2) for k in (-4, -3, -2, -1, 1, 2, 3, 4)]
    total = exceptional = 0
    for arity in (1, 2, 3):
        for weights in product(coeff, repeat=arity):
            graph = []
            for x in product(SIGNS, repeat=arity):
                value = sum(a * b for a, b in zip(weights, x))
                if abs(value) == 1:
                    graph.append(x + (int(value),))
            unit_ternary = arity == 3 and all(abs(a) == 1 for a in weights)
            if unit_ternary:
                assert len(graph) == 6
                assert set(graph) != parity_closure(graph, arity + 1)
                exceptional += 1
            else:
                assert len(graph) <= 4
                assert set(graph) == parity_closure(graph, arity + 1)
            total += 1
    return total, exceptional


def consistent(rows, rhs):
    """Exact rational consistency of a small system, including dependent rows."""
    echelon = {}
    for left, value in zip(rows, rhs):
        row = [Fraction(x) for x in (*left, value)]
        for pivot, saved in sorted(echelon.items()):
            factor = row[pivot]
            row = [a - factor*b for a, b in zip(row, saved)]
        pivot = next((j for j, a in enumerate(row[:-1]) if a), None)
        if pivot is None:
            if row[-1]:
                return False
        else:
            echelon[pivot] = [a/row[pivot] for a in row]
    return True


def verify_hidden_projection():
    pivots = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    counts = []
    for last in ((2, 1, -2), (1, 2, 2)):
        chart = pivots + [(1, 2, -2), last]
        global_words = set()
        for x in product(SIGNS, repeat=3):
            word = tuple(sum(a*b for a, b in zip(x, row)) for row in chart)
            if all(abs(v) == 1 for v in word):
                global_words.add(word)
        # Scramble both the site order and the rational parameter basis.
        order = [4, 2, 3, 1, 0]
        oblique = [(a+b, b+c, a+b+c) for a, b, c in (chart[i] for i in order)]
        relations = set()
        empty_scope = False
        for size in range(1, 5):
            for scope in combinations(range(len(chart)), size):
                rows = [oblique[i] for i in scope]
                tuples = [x for x in product(SIGNS, repeat=size) if consistent(rows, x)]
                if not tuples:
                    empty_scope = True
                    continue
                for i, j in combinations(range(size), 2):
                    values = {x[i]*x[j] for x in tuples}
                    if len(values) == 1:
                        relations.add((scope[i], scope[j], values.pop()))
        recovered = {x for x in product(SIGNS, repeat=len(chart))
                     if not empty_scope and all(x[i]*x[j] == s for i, j, s in relations)}
        assert recovered == {tuple(x[i] for i in order) for x in global_words}
        counts.append(len(recovered))
    assert counts == [2, 0]
    return counts


def one_step(row, identifications):
    """Collect coefficients after signed substitution; classify the local graph."""
    reduced = {}
    for i, a in row:
        j, sign = identifications.get(i, (i, 1))
        reduced[j] = reduced.get(j, 0) + sign * a
    support = [j for j, a in reduced.items() if a]
    if not support:
        return "tautology", []
    words = [x for x in product(SIGNS, repeat=len(support))
             if sum(x[i]*reduced[j] for i, j in enumerate(support)) == 0]
    if not words:
        return "empty", []
    if len(words) == 6:
        assert len(support) == 4 and len({abs(reduced[j]) for j in support}) == 1
        return "balanced", []
    assert set(words) == parity_closure(words, len(support))
    equations = []
    for i, j in combinations(range(len(support)), 2):
        values = {x[i]*x[j] for x in words}
        if len(values) == 1:
            equations.append((support[i], support[j], values.pop()))
    return "parities", equations


def verify_short_rows():
    # Five source triples on a 5-cycle with one extra old leaf per edge.
    # Its incidence graph has girth 10. B = [C | I] appends another private site.
    rows = [((i, 1), ((i+1) % 5, -1), (5+i, 1), (10+i, 1)) for i in range(5)]
    chart = [tuple(int(i == j) for j in range(10)) for i in range(10)]
    chart.extend(tuple(-dict(row).get(i, 0) for i in range(10)) for row in rows)
    found = []
    tests = 0
    for size in range(1, 5):
        for scope in combinations(range(15), size):
            tests += 1
            coefficients = [chart[i] for i in scope]
            # A full row-rank system allows every standard basis right-hand side.
            if any(not consistent(coefficients, [int(i == j) for i in range(size)])
                   for j in range(size)):
                found.append(scope)
    assert set(found) == {tuple(sorted(i for i, _ in row)) for row in rows}
    assert all(one_step(row, {}) == ("balanced", []) for row in rows)

    four = tuple((i, 1) for i in range(4))
    assert one_step(four, {1: (0, -1)}) == ("parities", [(2, 3, -1)])
    assert one_step(four, {1: (0, -1), 3: (2, -1)}) == ("tautology", [])
    assert one_step(four, {1: (0, 1), 2: (0, 1)}) == ("empty", [])
    assert one_step(((4, 1),), {}) == ("empty", [])
    # Two independent equations, their difference, and an unrelated free component.
    # A sign word on the basis always extends both ways on the free site.
    first = (1, 1, 1, 1, 0, 0)
    second = (1, -1, 0, 1, 1, 0)
    combined = tuple(a-b for a, b in zip(first, second))
    lifted = 0
    for x in product(SIGNS, repeat=5):
        for y in (-1, 1):
            word = x + (y,)
            values = [sum(a*b for a, b in zip(eq, word))
                      for eq in (first, second, combined)]
            if values[:2] == [0, 0]:
                lifted += 1
                assert values[2] == 0
    assert lifted > 0
    return tests, len(found), lifted


if __name__ == "__main__":
    fano = [tuple(((i + shift) % 7, 1) for shift in (0, 1, 3)) for i in range(7)]
    assert verify_instance(7, fano) == (1, 0)
    gap, perfect = verify_instance(7, fano[:-1])
    assert gap == 0 and perfect > 0
    mixed = [((0, -1), (1, 1), (2, -1)), ((1, -1), (2, -1), (3, 1))]
    assert verify_instance(4, mixed)[0] == 0
    print(f"272 original words on three signed formulas, Fano optimum one, "
          f"{perfect} passing punctured-Fano words with verified profiles.")
    print("Exact local sign graphs and exceptional ternary forms:", verify_charts())
    print("Words after hidden-chart pair propagation on two five-site controls:",
          verify_hidden_projection())
    print("Short scopes tested, surviving four-site relations, rank-basis lifts:",
          verify_short_rows())
