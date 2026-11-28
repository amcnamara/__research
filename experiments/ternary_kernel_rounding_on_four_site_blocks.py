"""Exact finite controls for rounding site forms in the ternary block kernel."""

from collections import Counter
from itertools import combinations, product

from cubic_monotone_four_site_sat_gap import regularize, structure


def reduced_rows(rows, width):
    matrix = [[value % 3 for value in row] for row in rows]
    pivots = []
    for col in range(width):
        dest = len(pivots)
        source = next((i for i in range(dest, len(matrix)) if matrix[i][col]), None)
        if source is None:
            continue
        matrix[dest], matrix[source] = matrix[source], matrix[dest]
        row = matrix[dest]
        if row[col] == 2:
            row[:] = [(-a) % 3 for a in row]
        for i, other in enumerate(matrix):
            if i != dest and other[col]:
                scale = other[col]
                other[:] = [(a - scale * b) % 3 for a, b in zip(other, row)]
        pivots.append(col)
    return matrix[:len(pivots)], pivots


def signed_form(lit, forms):
    row = forms[abs(lit) - 1]
    return row if lit > 0 else tuple((-a) % 3 for a in row)


def site_forms(equations, n):
    matrix = []
    for row in equations:
        coefficients = [0] * n
        for lit in row:
            coefficients[abs(lit) - 1] += 1 if lit > 0 else -1
        matrix.append(coefficients)
    reduced, pivots = reduced_rows(matrix, n)
    free = [i for i in range(n) if i not in pivots]
    forms = [None] * n
    for col, axis in enumerate(free):
        forms[axis] = tuple(int(j == col) for j in range(len(free)))
    for i, row in zip(pivots, reduced):
        forms[i] = tuple((-row[j]) % 3 for j in free)
    for equation in equations:
        evaluated = [signed_form(lit, forms) for lit in equation]
        assert all(sum(column) % 3 == 0 for column in zip(*evaluated))
    return forms


def projective(form):
    leading = next(a for a in form if a)
    return (form, 1) if leading == 1 else (tuple((-a) % 3 for a in form), -1)


def raw_loss(blocks, word):
    return sum(sum(word[abs(x) - 1] * (1 if x > 0 else -1) for x in row) ** 2 // 4
               for row in blocks)


def solve(blocks):
    equations = list(blocks)
    n = max(abs(lit) for row in blocks for lit in row)
    rounds = 0
    while True:
        forms = site_forms(equations, n)
        if any(not any(form) for form in forms):
            return None
        add = set()
        for block in blocks:
            vectors = [signed_form(lit, forms) for lit in block]
            types = [projective(v) for v in vectors]
            if any((direction, -sign) in types for direction, sign in types):
                continue
            for i, j in combinations(range(4), 2):
                if vectors[i] == vectors[j]:
                    for k in range(4):
                        if k not in (i, j):
                            # Both remaining literals must oppose either of the equal pair.
                            add.add((block[i], block[k]))
                    break
        if not add:
            break
        rounds += 1
        equations.extend(sorted(add))

    oriented = [projective(form) for form in forms]
    directions = {key: i for i, key in enumerate(sorted(set(k for k, _ in oriented)))}
    coefficients = []
    residual = 0
    for block in blocks:
        row = Counter()
        evaluated = [signed_form(lit, forms) for lit in block]
        for v in evaluated:
            key, sign = projective(v)
            row[directions[key]] += sign
        row = {i: value for i, value in row.items() if value}
        if row:
            assert len(row) == 4 and all(abs(value) == 1 for value in row.values())
            assert len(reduced_rows(evaluated, len(forms[0]))[1]) == 3
            residual += 1
        coefficients.append(row)

    assigned = {}

    def expected_numerator():
        total = 0
        for row in coefficients:
            fixed = sum(value * assigned[i] for i, value in row.items() if i in assigned)
            total += fixed * fixed + sum(value * value for i, value in row.items() if i not in assigned)
        return total

    assert expected_numerator() == 4 * residual
    for i in range(len(directions)):
        assigned[i] = -1
        minus = expected_numerator()
        assigned[i] = 1
        if minus <= expected_numerator():
            assigned[i] = -1
    word = tuple(sign * assigned[directions[key]] for key, sign in oriented)
    loss = raw_loss(blocks, word)
    assert 4 * loss == expected_numerator() <= 4 * residual
    return rounds, len(forms[0]), residual, loss, word


def plane_control():
    points = [v for v in product(range(3), repeat=2) if any(v)]
    orientations = 0
    for vectors in combinations(points, 4):
        if len({projective(v)[0] for v in vectors}) == 4:
            orientations += 1
            assert any(sum(column) % 3 for column in zip(*vectors))
    assert orientations == 16


def signed_control():
    blocks = [(1, -3, 4, 5), (-2, -3, 4, 5), (1, -2, 6, -7)]
    before = site_forms(blocks, 7)
    assert signed_form(1, before) == signed_form(-2, before)
    assert len(set(projective(signed_form(x, before))[0] for x in blocks[-1])) == 3
    rounds, _, residual, loss, word = solve(blocks)
    assert rounds == 1 and residual == 2 and word[0] == -word[5] == word[6]
    perfect = [w for w in product((-1, 1), repeat=7) if raw_loss(blocks, w) == 0]
    assert perfect and all(w[0] == -w[5] == w[6] for w in perfect)
    blocked = [(1, 2, 3, 4), (-1, 2, 3, 4)]
    assert solve(blocked) is None and min(raw_loss(blocked, w) for w in product((-1, 1), repeat=4)) == 1
    print(f"Signed guard: {rounds} propagation round, {len(perfect)} perfect words, rounded loss {loss}.")


def prism_control(size):
    edges = [(layer * size + i, layer * size + (i + 1) % size)
             for layer in (0, 1) for i in range(size)]
    edges.extend((i, size + i) for i in range(size))
    blocks = [(2 * i + 1, 2 * i + 2, 2 * j + 1, 2 * j + 2) for i, j in edges]
    assert set(Counter(lit for row in blocks for lit in row).values()) == {3}
    rounds, dimension, residual, loss, _ = solve(blocks)
    assert (rounds, dimension, residual, loss) == (0, 2 * size, 0, 0)
    return len(blocks)


def cubic_fano():
    lines = [row for row in combinations(range(7), 3) if (row[0] + 1) ^ (row[1] + 1) == row[2] + 1]
    base = [row + (7 + i,) for i, row in enumerate(lines)]
    candidates = []
    for values in product((-1, 1), repeat=7):
        private = tuple(-1 if sum(values[v] for v in row) > 0 else 1 for row in lines)
        word = values + private
        score = sum(sum(word[v] for v in row) ** 2 // 4 for row in base)
        candidates.append((score, word))
    optimum, word = min(candidates)
    assert optimum == 1
    rows, upper = regularize(base, word)
    structure(rows, len(upper))
    blocks = [tuple(v + 1 for v in row) for row in rows]
    assert raw_loss(blocks, upper) == 16 * optimum
    rounds, dimension, residual, loss, _ = solve(blocks)
    assert (rounds, residual) == (0, len(blocks)) and 16 <= loss <= residual
    print(f"Cubic Fano: {len(upper)} sites, {residual} rank-three blocks, dimension {dimension}, "
          f"certified optimum 16 and rounded loss {loss}.")


def density_floor_control():
    # Four parallel classes in the affine plane of order three. Any two blocks meet once.
    blocks = [(1 + i, 4 + j, 7 + (i + j) % 3, 10 + (i + 2 * j) % 3)
              for i in range(3) for j in range(3)]
    structure([tuple(x - 1 for x in row) for row in blocks], 12)
    forms = site_forms(blocks, 12)
    dimension = len(forms[0])
    assert dimension == 6

    def check(subforms, subdimension):
        count = 0
        for row in blocks:
            values = [projective(subforms[x - 1]) for x in row]
            count += all((key, -sign) not in values for key, sign in values)
        assert 7 * count + 9 * (dimension - subdimension) >= len(blocks)
        return count

    assert check(forms, dimension) == len(blocks)
    perfect = [1] * 3 + [2] * 3 + [1] * 3 + [2] * 3
    counts = Counter()
    for coefficients in product(range(3), repeat=dimension):
        extra = [sum(a * b for a, b in zip(form, coefficients)) % 3 for form in forms]
        independent = any((a * perfect[0] - extra[0] * b) % 3 for a, b in zip(extra, perfect))
        subforms = list(zip(perfect, extra))
        counts[check(subforms, 1 + int(independent))] += 1
    assert counts[0] and any(0 < count < len(blocks) for count in counts)
    print(f"Density floor: {sum(counts.values())} kernel vectors added to one witness span, "
          f"unpaired row counts {sorted(counts)}.")


if __name__ == "__main__":
    plane_control()
    signed_control()
    print(f"Odd prisms: {sum(prism_control(n) for n in (3, 5, 11))} fully cubic blocks, zero loss.")
    cubic_fano()
    density_floor_control()
