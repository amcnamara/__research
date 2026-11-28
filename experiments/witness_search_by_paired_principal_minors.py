"""Independent finite controls for paired principal minors and sparse syndrome directions."""

from functools import lru_cache
from itertools import combinations, product
from random import Random


def mul(a, b):
    # GF(4) in the basis 1, w, with w^2 = w+1.
    high = (a << 1) ^ (7 if a & 2 else 0)
    return (a if b & 1 else 0) ^ (high if b & 2 else 0)


def xor_sum(values):
    result = 0
    for value in values:
        result ^= value
    return result


def determinant(matrix):
    rows = [r.copy() for r in matrix]
    value = 1
    for column in range(len(rows)):
        pivot = next((j for j in range(column, len(rows)) if rows[j][column]), None)
        if pivot is None:
            return 0
        rows[column], rows[pivot] = rows[pivot], rows[column]
        scale = rows[column][column]
        value = mul(value, scale)
        for row in rows[column + 1:]:
            ratio = mul(row[column], mul(scale, scale))
            for j in range(column, len(row)):
                row[j] ^= mul(ratio, rows[column][j])
    return value


def pfaffian_evaluator(matrix):
    @lru_cache(maxsize=None)
    def matching_sum(vertices):
        if not vertices:
            return 1
        source, *others = vertices
        return xor_sum(mul(matrix[source][target], matching_sum(tuple(others[:i] + others[i+1:])))
                       for i, target in enumerate(others) if matrix[source][target])
    return matching_sum


def compare_pair_coefficients(rng, size, guards):
    base = [[0] * size for _ in range(size)]
    for i in range(size):
        for j in range(i + 1):
            base[i][j] = base[j][i] = rng.randrange(4)
    total = size + 2 * guards
    bordered = [[0] * total for _ in range(total)]
    for i, row in enumerate(base):
        bordered[i][:size] = row
    updates, factors = [], []
    for guard in range(guards):
        while True:
            a, b, c = (rng.randrange(4) for _ in range(3))
            delta = mul(a, c) ^ mul(b, b)
            if delta:
                break
        columns = [(rng.randrange(4), rng.randrange(4)) for _ in range(size)]
        if guard % 3 == 0:  # A single live port paired with a zero port.
            a, b, c, delta = 1, 0, 1, 1
            columns = [(x, 0) for x, _ in columns]
        first = size + 2 * guard
        for i, (x, y) in enumerate(columns):
            bordered[i][first] = bordered[first][i] = x
            bordered[i][first + 1] = bordered[first + 1][i] = y
        inv_delta = mul(delta, delta)
        factors.append(inv_delta)
        bordered[first][first], bordered[first + 1][first + 1] = mul(c, inv_delta), mul(a, inv_delta)
        bordered[first][first + 1] = bordered[first + 1][first] = mul(b, inv_delta)
        updates.append([[mul(x, mul(a, z) ^ mul(b, t)) ^ mul(y, mul(b, z) ^ mul(c, t))
                         for z, t in columns] for x, y in columns])
    roots = [mul(row[i], row[i]) for i, row in enumerate(bordered)]
    alternating = [[v ^ mul(roots[i], roots[j]) for j, v in enumerate(row)]
                   for i, row in enumerate(bordered)]
    if total % 2:
        for i in range(total):
            alternating[i].append(roots[i])
        alternating.append(roots + [0])
    assert all(not row[i] for i, row in enumerate(alternating))
    coefficient = pfaffian_evaluator(alternating)
    support = {}
    for bits in product(range(2), repeat=guards):
        selected = [i for i, active in enumerate(bits) if active]
        direct = [[base[i][j] ^ xor_sum(updates[g][i][j] for g in selected)
                   for j in range(size)] for i in range(size)]
        value = determinant(direct)
        for g in selected:
            value = mul(value, factors[g])
        retained = list(range(size))
        for g in selected:
            retained.extend([size + 2*g, size + 2*g + 1])
        if total % 2:
            retained.append(total)
        label = coefficient(tuple(retained))
        assert mul(label, label) == value
        support[bits] = bool(value)
    prefix = ()
    if any(support.values()):
        for j in range(guards):
            bit = next(b for b in range(2) if any(v and w[:j+1] == prefix + (b,) for w, v in support.items()))
            prefix += (bit,)
        assert support[prefix]
    return len(support), sum(support.values())


def basis(rows):
    echelon = {}
    for original in rows:
        row = original
        while row:
            pivot = row.bit_length()-1
            if pivot not in echelon:
                echelon[pivot] = row
                break
            row ^= echelon[pivot]
    return list(echelon.values())


def kernel(rows, n):
    echelon = {r.bit_length()-1: r for r in basis(rows)}
    null = []
    for free in range(n):
        if free in echelon:
            continue
        vector = 1 << free
        for pivot, row in sorted(echelon.items()):
            if (vector & row).bit_count() % 2:
                vector |= 1 << pivot
        null.append(vector)
    return null


def affected(maps, direction):
    return sum(any((direction & r).bit_count() % 2 for r in rows) for rows in maps)


def sparse_dimension(maps, n):
    candidates = []
    for excluded in combinations(range(len(maps)), min(2, len(maps))):
        candidates.extend(kernel([r for j, rows in enumerate(maps) if j not in excluded for r in rows], n))
    assert all(affected(maps, v) <= 2 for v in candidates)
    return len(basis(candidates))


def check_surviving_directions(rng):
    for n in range(2, 9):
        for _ in range(25):
            maps = [[rng.randrange(1 << n) for _ in range(rng.randint(1, 3))]
                    for _ in range(rng.randint(2, 7))]
            expected = len(basis(v for v in range(1 << n) if affected(maps, v) <= 2))
            assert sparse_dimension(maps, n) == expected
    for n in range(6, 21, 2):
        maps = [[(1 << i) ^ (1 << ((i + j) % n)) for j in (1, 2)] for i in range(n)]
        assert sparse_dimension(maps, n) == 1
        assert affected(maps, sum(1 << i for i in range(0, n, 2))) == n
    return 175, 8


def scrambled_graphs(rng):
    edges = list(combinations(range(4), 2))
    hits = [[i for i, edge in enumerate(edges) if v in edge] for v in range(4)]
    n = len(edges)
    for _ in range(24):
        change = [1 << i for i in range(n)]
        for _ in range(35):
            i, j = rng.sample(range(n), 2)
            change[i] ^= change[j]
        signs = [rng.randrange(4) for _ in hits]
        maps = [[change[a] ^ change[c], change[b] ^ change[c]] for a, b, c in hits]
        vectors = []
        for pair in combinations(range(4), 2):
            outside = [r for j, rows in enumerate(maps) if j not in pair for r in rows]
            for v in kernel(outside, n):
                if len(basis(vectors + [v])) > len(vectors):
                    vectors.append(v)
        assert len(vectors) == n and all(affected(maps, v) <= 2 for v in vectors)
        cols = [[((v & p).bit_count() % 2) ^ (2 * ((v & q).bit_count() % 2))
                 for p, q in maps] for v in vectors]
        recovered = set()
        for mask in range(1 << n):
            active = [i for i in range(n) if mask & (1 << i)]
            scalar = [signs[j] ^ xor_sum(cols[i][j] for i in active) for j in range(len(hits))]
            if all(scalar):
                recovered.add(xor_sum(vectors[i] for i in active))
        brute = set()
        for raw in range(1 << n):
            physical = [(raw & row).bit_count() % 2 for row in change]
            if all(len({physical[a] ^ (s & 1), physical[b] ^ (s >> 1), physical[c]}) > 1
                   for (a, b, c), s in zip(hits, signs)):
                brute.add(raw)
        assert recovered == brute and brute
    return 24 * (1 << n)


def local_signatures():
    for signs, word in product(product(range(2), repeat=3), repeat=2):
        a, b, c = (x ^ y for x, y in zip(signs, word))
        assert bool(a ^ mul(2, b) ^ mul(3, c)) == (len({a, b, c}) > 1)
    equality_candidates = 0
    for a, b, c, d, e, f in product(range(4), repeat=6):
        matrix = [[a, b, c], [b, d, e], [c, e, f]]
        if a or d or f:
            continue
        if b or c or e:  # Off-diagonal square is the two-site minor.
            continue
        equality_candidates += 1
        assert determinant(matrix) == 0
    return 64, 4**6, equality_candidates


if __name__ == "__main__":
    rng = Random(4817)
    checks = [compare_pair_coefficients(rng, n, k) for n in range(1, 6)
              for k in range(1, 5) for _ in range(12)]
    print("Pair coefficients and nonempty even supports:", sum(c for c, _ in checks),
          sum(count > 0 and count % 2 == 0 for _, count in checks))
    print("Sparse-direction comparisons and connected occurrence-three cycles:", *check_surviving_directions(rng))
    print("Scrambled coupled NAE words compared with the scalar construction:", scrambled_graphs(rng))
    print("Signed NAE inputs, symmetric ternary matrices, surviving zero proper minors:", *local_signatures())
