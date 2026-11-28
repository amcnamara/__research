"""Finite exact controls for native signed NAE on double covers."""
from itertools import combinations, product

SIGNS = (-1, 1)
FACES = tuple(combinations(range(4), 3))
BASE_SIGNS = ((1, 1, 1), (1, -1, -1), (1, -1, 1), (1, -1, -1))


def fails(row, word):
    return len({sign * word[site] for site, sign in row}) == 1


def lifted_loss(base, twisted, plus, minus):
    total = 0
    for base_row, twisted_row in zip(base, twisted):
        for sheet in (1, -1):
            literals = []
            for (site, sign), (other, target) in zip(base_row, twisted_row):
                assert site == other
                word = plus if sheet * sign * target == 1 else minus
                literals.append(sign * word[site])
            total += len(set(literals)) == 1
    return total


def quadratic(rows, vector):
    return sum(a * b * vector[i] * vector[j]
               for row in rows for (i, a), (j, b) in combinations(row, 2))


def complete(rows, vector):
    word = list(vector)
    for i, spin in enumerate(word):
        if spin == 0:
            word[i] = min(SIGNS, key=lambda t: quadratic(rows, word[:i] + [t] + word[i+1:]))
    return word


def cell_controls():
    words = tuple(product(SIGNS, repeat=4))
    base = [tuple(zip(face, signs)) for face, signs in zip(FACES, BASE_SIGNS)]
    assert all(sum(fails(row, word) for row in base) == 1 for word in words)
    trials = 0
    for signed in product(SIGNS, repeat=3):
        signs = (*signed, 1)
        twisted = [tuple((i, signs[i]) for i in face) for face in FACES]
        for plus, minus in product(words, repeat=2):
            v = [(p - m) // 2 for p, m in zip(plus, minus)]
            actual = lifted_loss(base, twisted, plus, minus)
            assert 2 * actual == sum(a * b for a, b in zip(signs, v)) ** 2 + v.count(0)
            recovered = complete(twisted, v)
            assert 2 * sum(fails(row, recovered) for row in twisted) <= actual
            assert 2 * fails(twisted[0], recovered) <= actual
            if actual == 0:
                assert tuple(v) == plus
            trials += 1
    return trials


def sharp_control():
    left, right = (0, 1, 2), (2, 3, 4)
    classes = tuple((1, a, b) for a, b in product(SIGNS, repeat=2))
    fixed = ((1, 1, 1),) * 4
    base = [tuple(zip(left, s)) for s in fixed] + [tuple(zip(right, s)) for s in classes]
    twisted = [tuple(zip(left, s)) for s in classes] + [tuple(zip(right, s)) for s in fixed]
    words = tuple(product(SIGNS, repeat=5))
    assert all(min(sum(fails(row, word) for row in formula) for word in words) == 1
               for formula in (base, twisted))
    min_loss = 16
    for plus, minus in product(words, repeat=2):
        u = [(a + b) // 2 for a, b in zip(plus, minus)]
        v = [(a - b) // 2 for a, b in zip(plus, minus)]
        cost = lifted_loss(base, twisted, plus, minus)
        assert 2 * cost == 8 + quadratic(base, u) + quadratic(twisted, v)
        min_loss = min(min_loss, cost)
    assert min_loss == 0


if __name__ == '__main__':
    print(f'{cell_controls()} signed tetrahedron fillings passed the exact loss and word tests.')
    sharp_control()
    print('All 1024 connected five-fiber words checked; mixed optimum 0 and both pure minima 1/8.')
