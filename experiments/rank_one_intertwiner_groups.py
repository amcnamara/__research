"""Finite binary checks for rank-one-intertwiner-groups.md. Standard library only."""
from itertools import combinations, product
from random import Random


def reduce_word(value, pivots):
    for pivot in sorted(pivots, reverse=True):
        if value >> pivot & 1:
            value ^= pivots[pivot]
    return value


def basis(vectors):
    pivots = {}
    for vector in vectors:
        rem = reduce_word(vector, pivots)
        if rem:
            pivots[rem.bit_length() - 1] = rem
    return pivots


def kernel(columns):
    """Coefficient vectors of the linear dependencies among columns."""
    images, preimages, dependencies = {}, {}, []
    for index, image in enumerate(columns):
        coeff = 1 << index
        while image and image.bit_length() - 1 in images:
            pivot = image.bit_length() - 1
            image ^= images[pivot]
            coeff ^= preimages[pivot]
        if image:
            pivot = image.bit_length() - 1
            images[pivot] = image
            preimages[pivot] = coeff
        else:
            dependencies.append(coeff)
    return dependencies


def combine(vectors, coeff):
    value = 0
    while coeff:
        pos = coeff & -coeff
        value ^= vectors[pos.bit_length() - 1]
        coeff ^= pos
    return value


def rank(matrix, n):
    mask = (1 << n) - 1
    return len(basis((matrix >> (r*n)) & mask for r in range(n)))


def unit(i, j, n):
    return 1 << (i*n+j)


def outer(left, right, n):
    return sum(right << (i*n) for i in range(n) if left >> i & 1)


def action(matrix, vector, n):
    return sum(((matrix >> (i*n) & vector).bit_count() % 2) << i for i in range(n))


def transpose(matrix, n):
    return sum(unit(j, i, n) for i, j in product(range(n), repeat=2)
               if matrix & unit(i, j, n))


def mul(left, right, n):
    mask = (1 << n) - 1
    rows = [(right >> (i*n)) & mask for i in range(n)]
    return sum(combine(rows, left >> (i*n) & mask) << (i*n) for i in range(n))


def joined_outputs(outputs, width):
    return sum(output << (index*width) for index, output in enumerate(outputs))


def test_operators(space, n):
    size = n*n
    units = [1 << i for i in range(size)]
    left, right, symmetric = [], [], []
    for op in units:
        products = [mul(op, matrix, n) for matrix in space]
        left.append(joined_outputs(products, size))
        right.append(joined_outputs((mul(matrix, op, n) for matrix in space), size))
        symmetric.append(joined_outputs((m ^ transpose(m, n) for m in products), size))
    return kernel(left + right), kernel(symmetric)


def qualified(space, n, left_head=1, right_head=1):
    pivots = basis(space)
    return {(u, v) for u in range(1 << n) for v in range(1 << n)
            if (u & left_head).bit_count() % 2 and (v & right_head).bit_count() % 2
            and not reduce_word(outer(u, v, n), pivots)}


def field_mul(left, right, polynomial):
    degree = polynomial.bit_length() - 1
    value = 0
    while right:
        if right & 1:
            value ^= left
        right >>= 1
        left <<= 1
        if left >> degree:
            left ^= polynomial
    return value


def regular(coefficient, polynomial):
    n = polynomial.bit_length() - 1
    return transpose(sum(field_mul(coefficient, 1 << j, polynomial) << (j*n)
                         for j in range(n)), n)


def minor_2_vector(matrix, n):
    pairs = list(combinations(range(n), 2))
    out = 0
    for i, j in pairs:
        row, other = matrix >> (i*n), matrix >> (j*n)
        for a, b in pairs:
            det = ((row >> a & other >> b) ^ (row >> b & other >> a)) & 1
            out = (out << 1) | det
    return out


def closure(space, n):
    space = list(basis(space).values())
    while True:
        linear = [minor_2_vector(matrix, n) for matrix in space]
        polar = basis(minor_2_vector(space[i] ^ space[j], n) ^ linear[i] ^ linear[j]
                      for i, j in combinations(range(len(space)), 2))
        keep = kernel([reduce_word(col, polar) for col in linear])
        if len(keep) == len(space):
            return space
        space = [combine(space, word) for word in keep]


def subdet(matrix, n, rows, cols):
    selected = [sum(((matrix >> (i*n+j)) & 1) << k for k, j in enumerate(cols))
                for i in rows]
    return len(basis(selected)) == len(rows)


def check_field():
    totals = []
    for poly in [0b111, 0b1011, 0b10011, 0b100101, 0b1000011]:
        n = poly.bit_length() - 1
        matrices = [regular(x, poly) for x in range(1 << n)]
        assert all(rank(m, n) == n for m in matrices[1:])
        linears = [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]
        minors, products_of_minors = [], []
        for degree in range(2, n+1):
            sets = list(combinations(range(n), degree))
            for rows, cols in product(sets, repeat=2):
                truth = sum(subdet(m, n, rows, cols) << x for x, m in enumerate(matrices))
                minors.append(truth)
                if degree == 2:
                    products_of_minors.extend(truth & linear for linear in linears)
        bad = basis(minors)
        assert len(basis([*bad.values(), *linears])) == len(bad) + n
        assert len(bad) == (1 << n) - 1 - n
        weighted = basis([*minors, *products_of_minors])
        assert all(not reduce_word(linear, weighted) for linear in linears)
        totals.append((n, len(minors), len(bad)))
    return totals


def check_padding():
    n, poly = 6, 0b1000011
    field = [regular(1 << i, poly) for i in range(n)]
    decoys = [unit(2, 2, n), unit(2, 3, n), unit(3, 2, n)]
    small_units = [unit(i, j, n) for i, j in product(range(2), repeat=2)]
    rng = Random(20261127)
    base = [[], [small_units[0]], small_units, [small_units[0] ^ small_units[3]]]
    base.extend([[combine(small_units, rng.randrange(16)) for _ in range(rng.randrange(1, 5))]
                 for _ in range(12)])
    num_points, shrunk = 0, 0
    for old in base:
        original = qualified(old, n)
        padded = list(basis([*field, *decoys, *old]).values())
        assert qualified(padded, n) == original
        stable = closure(padded, n)
        assert qualified(stable, n) == original
        assert len(closure(stable, n)) == len(stable)
        assert all(not reduce_word(m, basis(stable)) for m in field + decoys)
        ordinary, left = test_operators(stable, n)
        _, right = test_operators([transpose(m, n) for m in stable], n)
        assert (len(ordinary), len(left), len(right)) == (1, 0, 0)
        num_points += len(original)
        shrunk += len(stable) < len(padded)
    return len(base), num_points, shrunk


def scramble(n, rng):
    rows = [1 << i for i in range(n)]
    for _ in range(6*n):
        i, j = rng.sample(range(n), 2)
        rows[i] ^= rows[j]
    return joined_outputs(rows, n)


def eigenword(vector, ops, n):
    label = []
    for op in ops:
        value = action(op, vector, n)
        if value not in (0, vector):
            return None
        label.append(bool(value))
    return tuple(label)


def check_grouping():
    rng = Random(301)
    total = hits = 0
    for n in (3, 4, 5):
        space = [unit(0, 0, n)]
        for i in range(1, n):
            space.append(unit(i, i, n))
            for j in range(1, i):
                space.append(unit(i, j, n) ^ unit(j, i, n))
        for _ in range(8):
            a, b = scramble(n, rng), scramble(n, rng)
            mixed = [mul(mul(a, z, n), b, n) for z in space]
            lh, rh = rng.randrange(1, 1 << n), rng.randrange(1, 1 << n)
            points = qualified(mixed, n, lh, rh)
            ordinary, graphs = test_operators(mixed, n)
            assert len(ordinary) == 2
            mask = (1 << (n*n)) - 1
            ll = [pair & mask for pair in ordinary]
            rr = [transpose(pair >> (n*n), n) for pair in ordinary]
            labels_u = {v: eigenword(v, ll, n) for v in range(1, 1 << n)}
            labels_v = {v: eigenword(v, rr, n) for v in range(1, 1 << n)}
            rectangles, graphs_seen = set(), set()
            pivots = basis(mixed)
            for u, v in product(range(1, 1 << n), repeat=2):
                if not ((u & lh).bit_count() % 2 and (v & rh).bit_count() % 2):
                    continue
                if labels_u[u] is None or labels_u[u] != labels_v[v]:
                    continue
                if not reduce_word(outer(u, v, n), pivots):
                    rectangles.add((u, v))
                image = next((image for t in graphs if (image := action(t, u, n))), None)
                if image == v and not reduce_word(outer(u, v, n), pivots):
                    graphs_seen.add((u, v))
            assert points == rectangles == graphs_seen
            expected = set()
            for vector in [1, *range(2, 1 << n, 2)]:
                u, v = action(a, vector, n), action(transpose(b, n), vector, n)
                if (u & lh).bit_count() % 2 and (v & rh).bit_count() % 2:
                    expected.add((u, v))
            assert expected == points
            total += 1
            hits += len(points)
    return total, hits


def check_raw():
    from affine_selector_fourier_groups import affine_clauses, and_clauses, group_count

    totals = []
    for n in (2, 3, 4):
        gates = set()
        cells = {}
        for i, j in product(range(n), repeat=2):
            out = 2*n + 1 + i*n+j
            cells[i, j] = out
            gates.update(and_clauses(i+1, n+j+1, out))
        base = gates | {(1,), (n+1,)}
        for i, j in combinations(range(n), 2):
            base.update(affine_clauses([cells[i, j], cells[j, i]], 0))
        cases = [base, base | {(-cells[0, 0],)},
                 base | {(-cells[i, 0],) for i in range(1, n)}]
        values = [group_count(case)[0] for case in cases]
        assert values == [1 << (n-1), 0, 1]
        totals.append(values)
    return totals


if __name__ == "__main__":
    print("field degree, bare minors checked, dimension of their joint span:", check_field())
    print("padded cases, qualified rank-one points, strict closure cases:", check_padding())
    print("hidden direct sums, qualified points recovered:", check_grouping())
    print("raw mixed-CNF counts by symmetric grid size:", check_raw())
