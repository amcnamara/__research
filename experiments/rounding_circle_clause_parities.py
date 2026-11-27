"""Exact small controls for incidence saturation, two field seeds and angular carry rounding."""
from fractions import Fraction
from itertools import combinations, product
from math import lcm


def diagonalize(matrix):
    """Unimodular Euclidean elimination for the small controls. Divisibility ordering is unnecessary."""
    a = [row[:] for row in matrix]
    m, n = len(a), len(a[0])
    identity = lambda size: [[int(i == j) for j in range(size)] for i in range(size)]
    u, v = identity(m), identity(n)
    for k in range(min(m, n)):
        pivot = next(((i, j) for i in range(k, m) for j in range(k, n) if a[i][j]), None)
        if pivot is None:
            break
        i, j = pivot
        for matrix_copy in (a, u):
            matrix_copy[k], matrix_copy[i] = matrix_copy[i], matrix_copy[k]
        for matrix_copy in (a, v):
            for row in matrix_copy:
                row[k], row[j] = row[j], row[k]
        while True:
            i = next((i for i in range(k + 1, m) if a[i][k]), None)
            if i is not None:
                q = a[i][k] // a[k][k]
                for mat in (a, u):
                    mat[i] = [x - q * y for x, y in zip(mat[i], mat[k])]
                if a[i][k]:
                    for mat in (a, u):
                        mat[k], mat[i] = mat[i], mat[k]
                continue
            j = next((j for j in range(k + 1, n) if a[k][j]), None)
            if j is None:
                break
            q = a[k][j] // a[k][k]
            for mat in (a, v):
                for row in mat:
                    row[j] -= q * row[k]
            if a[k][j]:
                for mat in (a, v):
                    for row in mat:
                        row[k], row[j] = row[j], row[k]
    mul = lambda x, y: [[sum(a * b for a, b in zip(row, col)) for col in zip(*y)] for row in x]
    assert mul(mul(u, matrix), v) == a
    diag = [a[i][i] for i in range(min(m, n)) if a[i][i]]
    assert sum(value != 0 for row in a for value in row) == len(diag)
    return u, diag, v


def incidence(q):
    rows = []
    for i, j in product(range(q), repeat=2):
        row = [0] * (3 * q)
        row[i], row[q + j], row[2 * q + (i + j) % q] = 1, 1, -1
        rows.append(row)
    return rows


def circle_sign(a, den):
    return 1 if 4 * (a % den) <= den or 4 * (a % den) >= 3 * den else -1


def code_and_seeds(q):
    rows = incidence(q)
    u, diag, v = diagonalize(rows)
    rank = len(diag)
    assert rank == 3 * q - 2
    row_masks = [sum((x % 2) << j for j, x in enumerate(row)) for row in u]
    word_masks = [sum((x % 2) << j for j, x in enumerate(col)) for col in zip(*rows)]
    binary = {0}
    for col in word_masks:
        binary |= {w ^ col for w in binary}
    bigger = {w for w in range(1 << (q * q))
              if all((h & w).bit_count() % 2 == 0 for h in row_masks[rank:])}
    carry = sum(((i + j) // q) << (q * i + j) for i, j in product(range(q), repeat=2))
    assert bigger == (binary | {w ^ carry for w in binary} if q % 2 == 0 else binary)
    if q % 2 == 0:
        assert min((carry ^ w).bit_count() for w in binary) == q * q // 4
    for w in sorted(bigger)[::max(1, len(bigger) // 19)]:
        target = [(w >> j) & 1 for j in range(q * q)]
        lifted = [sum(a * b for a, b in zip(row, target)) for row in u]
        y = [Fraction(c, 2 * d) for c, d in zip(lifted, diag)]
        phases = [sum(a * b for a, b in zip(row, y)) for row in v]
        for row, b in zip(rows, target):
            assert (sum(a * z for a, z in zip(row, phases)) - Fraction(b, 2)).denominator == 1
    h = [row[rank:] for row in v]
    p = 31
    pairs = [(h[i], h[q + j]) for i, j in product(range(q), repeat=2)]
    points = [[pow(t, k, p) for k in range(len(h[0]))] for t in range(p)]
    dot = lambda a, b: sum(x * y for x, y in zip(a, b)) % p
    left = next(t for t in points if all(dot(a, t) for a, _ in pairs))
    right = next(t for t in points if all((dot(a, left) * dot(b, t) - dot(b, left) * dot(a, t)) % p
                                           for a, b in pairs))
    for a, b in pairs:
        image = {((x * dot(a, left) + y * dot(a, right)) % p,
                  (x * dot(b, left) + y * dot(b, right)) % p) for x, y in product(range(p), repeat=2)}
        assert len(image) == p * p
    return len(bigger), len(binary), len(pairs)


def exact_cells(q):
    # Boundaries are grid lines of slope vertical, horizontal or -1. Each square
    # splits into two equal triangles, with these two representatives in the interiors.
    grid = lcm(4, 2 * q)
    den = 3 * grid
    offsets = [i * (den // (2 * q)) for i in range(q)]
    cells = list(product(range(grid), range(grid), (1, 2)))
    hist = [[0] * 8 for _ in range(q * q)]
    for x, y, center in cells:
        a = [circle_sign(z + 3 * x + center, den) for z in offsets]
        b = [circle_sign(z + 3 * y + center, den) for z in offsets]
        c = [circle_sign(z + 3 * (x + y) + 2 * center, den) for z in offsets]
        errors = 0
        for i, j in product(range(q), repeat=2):
            signs = (a[i], b[j], c[(i + j) % q])
            pattern = sum((spin < 0) << index for index, spin in enumerate(signs))
            hist[i * q + j][pattern] += 1
            errors += (pattern.bit_count() + (i + j) // q) % 2
        if not q % 2:
            assert errors == q * q // 4
    for i, j in product(range(q), repeat=2):
        for pattern, count in enumerate(hist[q * i + j]):
            wrong = (pattern.bit_count() + (i + j) // q) % 2
            assert 16 * count == len(cells) * (1 if wrong else 3)
    return len(cells), q * q * 8


def opposite_squares(q):
    h = q // 2
    seen = set()
    for i, j in product(range(h), repeat=2):
        cells = list(product((i, i + h), (j, j + h)))
        assert sum((a + b) // q for a, b in cells) % 2 == 1
        assert sorted((a + b) % q for a, b in cells)[::2] == sorted({(a + b) % q for a, b in cells})
        seen.update(cells)
    assert len(seen) == q * q
    return h * h


if __name__ == "__main__":
    print("Phase-code size, binary-code size, bijective field projections:",
          [code_and_seeds(q) for q in (2, 3, 4)])
    controls = [exact_cells(q) for q in (2, 3, 4, 6, 8)]
    print("Angular cells and exact native atoms:", tuple(map(sum, zip(*controls))))
    print("Odd-carry squares:", sum(opposite_squares(q) for q in (2, 4, 6, 8, 12, 16, 32)))
