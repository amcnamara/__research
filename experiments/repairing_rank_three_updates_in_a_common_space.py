"""Binary determinants on guard faces with a small common space of update repairs."""

from functools import reduce
from itertools import product
from operator import xor
from random import Random

from isolated_words_from_private_linear_fibers import basis, combine, outer, unflatten
from symmetric_private_equations_at_ranks_two_and_three import symmetric_factor


def rank(matrix, order):
    return len(basis(unflatten(matrix, order, order)))


def span(vectors):
    return {combine(vectors, mask) for mask in range(1 << len(vectors))}


def small_repair_space(matrices, order, budget):
    options = []
    for matrix in matrices:
        if rank(matrix, order) <= 2:
            continue
        assert rank(matrix, order) == 3
        image = basis(unflatten(matrix, order, order))
        possible = {outer(v, v, order) for v in span(image)}
        options.append({v for v in possible if rank(matrix ^ v, order) == 2})
        assert len(options[-1]) == 4

    def search(generators):
        space = span(generators)
        missed = next((group for group in options if group.isdisjoint(space)), None)
        if missed is None:
            return generators
        if len(generators) < budget:
            for candidate in sorted(missed):
                result = search(generators + [candidate])
                if result is not None:
                    return result
        return None

    return search([])


class BinaryGroupAlgebra:
    """Coefficients are packed bits indexed by exponent vectors modulo four."""

    def __init__(self, dimension):
        self.dimension = dimension
        self.size = 4**dimension
        self.products = [[self.add_exponents(i, j) for j in range(self.size)]
                         for i in range(self.size)]

    def add_exponents(self, i, j):
        index = 0
        for t in range(self.dimension):
            shift = 2*t
            digit = ((i >> shift) + (j >> shift)) % 4
            index |= digit << shift
        return index

    def tag(self, label, scalar):
        index = sum((scalar % 4) << (2*t)
                    for t in range(self.dimension) if label >> t & 1)
        return 1 << index

    def mul(self, a, b):
        if not a or not b:
            return 0
        if a == 1:
            return b
        if b == 1:
            return a
        total = 0
        for i in range(self.size):
            if a >> i & 1:
                for j in range(self.size):
                    if b >> j & 1:
                        total ^= 1 << self.products[i][j]
        return total

    def dot(self, row, vector):
        return reduce(xor, (self.mul(a, b) for a, b in zip(row, vector)), 0)

    def determinant(self, matrix):
        # If the trailing block is B, divide det(I+tM) formally by det(I+tB).
        # The first coefficients are 1, M_00, row*col, row*B*col, ...
        coefficients = [1]
        for start in reversed(range(len(matrix))):
            off = start + 1
            block = [row[off:] for row in matrix[off:]]
            row = matrix[start][off:]
            column = [r[start] for r in matrix[off:]]
            factor = [1, matrix[start][start]]
            for power in range(len(block)):
                factor.append(self.dot(row, column))
                if power + 1 < len(block):
                    column = [self.dot(b, column) for b in block]
            coefficients = [reduce(xor, (self.mul(coefficients[k], factor[j-k])
                                         for k in range(min(j+1, len(coefficients)))), 0)
                            for j in range(len(factor))]
        return coefficients[-1]


def weighted_determinant(order, base, updates, algebra):
    # Each update is (binary symmetric low-rank part, d-bit syndrome increment).
    factors = [(symmetric_factor(order, mat), label) for mat, label in updates]
    size = order + sum(len(cols) for (cols, _), _ in factors)
    border = [[0]*size for _ in range(size)]
    for i, row in enumerate(unflatten(base, order, order)):
        for j in range(order):
            border[i][j] = row >> j & 1
    scale = 1
    offset = order
    for (cols, core), label in factors:
        weight = algebra.tag(label, 2)
        if not cols:
            scale = algebra.mul(scale, 1 ^ weight)
            continue
        scale = algebra.mul(scale, weight)
        for k, column in enumerate(cols):
            for i in range(order):
                border[offset+k][i] = border[i][offset+k] = column >> i & 1
        if len(cols) == 1:
            # (1+weight)/weight = 1+weight for a group element of order two.
            border[offset][offset] = 1 ^ weight
        else:
            border[offset][offset] = core[1] >> 1
            border[offset+1][offset+1] = core[0] & 1
            off_diagonal = (core[0] >> 1) ^ algebra.tag(label, -1)
            border[offset][offset+1] = border[offset+1][offset] = off_diagonal
        offset += len(cols)
    return algebra.mul(scale, algebra.determinant(border))


def test_guard_faces(rng):
    count = odd = 0
    for dimension in (1, 2):
        algebra = BinaryGroupAlgebra(dimension)
        order, num_guards = 4, 3
        repairs = [outer(v, v, order) for v in range(1, dimension+1)]
        for _ in range(32):
            base = 0
            for _ in range(order):
                vector = rng.randrange(1 << order)
                base ^= outer(vector, vector, order)
            updates = []
            for _ in range(num_guards):
                label = rng.randrange(1 << dimension)
                update_rank = rng.randrange(3)
                cols = []
                while len(cols) < update_rank:
                    v = rng.randrange(1 << order)
                    if v not in span(cols):
                        cols.append(v)
                core = rng.choice((6, 7, 9, 14)) if update_rank == 2 else int(update_rank == 1)
                low = reduce(xor, (outer(x, y, order) for i, x in enumerate(cols)
                                  for j, y in enumerate(cols) if core >> (i*len(cols)+j) & 1), 0)
                updates.append((low, label))
            matrices = [low ^ combine(repairs, label) for low, label in updates]
            truth = [rank(base ^ combine(matrices, g), order) == order
                     for g in range(1 << num_guards)]
            for pins in product((-1, 0, 1), repeat=num_guards):
                pinned = sum((p == 1) << i for i, p in enumerate(pins))
                fixed = base ^ combine(matrices, pinned)
                free = [u for p, u in zip(pins, updates) if p < 0]
                actual = 0
                for s in range(1 << dimension):
                    total = weighted_determinant(order, fixed ^ combine(repairs, s), free, algebra)
                    actual ^= bool(total & algebra.tag(s, 2))
                expected = sum(v for g, v in enumerate(truth)
                               if all(p < 0 or p == (g >> i & 1) for i, p in enumerate(pins))) % 2
                assert actual == expected
                count += 1
                odd += expected
    return count, odd


def test_repairs(rng):
    checked = 0
    for order in (3, 4, 5):
        for _ in range(100):
            columns = []
            while len(columns) < 3:
                v = rng.randrange(1 << order)
                if v not in span(columns):
                    columns.append(v)
            matrix = reduce(xor, (outer(v, v, order) for v in columns))
            all_good = {v for v in range(1 << order) if rank(matrix ^ outer(v, v, order), order) == 2}
            assert all_good <= span(columns) and len(all_good) == 4
            assert small_repair_space([matrix], order, 1)
            checked += 1
    for k in range(1, 5):
        order = 3*k
        blocks = []
        for i in range(k):
            coordinates = [1 << (3*i+j) for j in range(3)]
            blocks.append(reduce(xor, (outer(v, v, order) for v in coordinates)))
        assert small_repair_space(blocks, order, k-1) is None
        assert len(small_repair_space(blocks, order, k)) == k
    # A shared-coordinate update on every otherwise disjoint two-coordinate block.
    order = 13
    shared = outer(1, 1, order)
    matrices = []
    for i in range(6):
        u, v = 1 << (2*i+1), 1 << (2*i+2)
        matrices.append(shared ^ outer(u, u, order) ^ outer(v, v, order))
    assert small_repair_space(matrices, order, 1) == [shared]
    return checked


if __name__ == '__main__':
    rng = Random(434)
    print('Pinned face checks and odd faces:', *test_guard_faces(rng))
    print('Rank-three repair sets checked against all vectors:', test_repairs(rng))
    print('Four disjoint-block lower bounds and one six-guard common repair passed.')
