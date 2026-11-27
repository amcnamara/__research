"""Check group actions on physical sampler graphs, packing and word identification."""

from fractions import Fraction
from itertools import permutations, product


def transform(labels, perm, flip=0):
    return tuple(labels[i] ^ flip for i in perm)


def agreement(a, b):
    return sum(x == y for x, y in zip(a, b))


def matrix_product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def packed_orthogonalization(orbit, group):
    size = len(orbit)
    k = 12
    gram = [[Fraction(agreement(a, b), len(a))**k for b in orbit] for a in orbit]
    rho = max(sum(row) - 1 for row in gram)
    assert rho < Fraction(1, 4)
    for perm in group:
        action = [orbit.index(transform(x, perm)) for x in orbit]
        assert all(gram[i][j] == gram[action[i]][action[j]]
                   for i in range(size) for j in range(size))

    # Newton-Schulz gives the inverse square root from the packed Gram alone.
    mat = [list(map(float, row)) for row in gram]
    ident = [[int(i == j) for j in range(size)] for i in range(size)]
    root = ident
    for _ in range(6):
        normal = matrix_product(matrix_product(root, mat), root)
        correction = [[(3 * ident[i][j] - normal[i][j]) / 2 for j in range(size)]
                      for i in range(size)]
        root = matrix_product(root, correction)
    normal = matrix_product(matrix_product(root, mat), root)
    assert max(abs(normal[i][j] - ident[i][j])
               for i in range(size) for j in range(size)) < 1e-12
    # E = V K^{-1/2}; its diagonal overlap with V gives the column distances.
    overlap = matrix_product(mat, root)
    assert all(2 - 2*overlap[i][i] < float(rho)**2 + 1e-12 for i in range(size))
    return size


def noncommuting_controls():
    # S3 acts on two seed bits by permuting the three nonzero strings.
    group = [tuple([0] + list(p)) for p in permutations(range(1, 4))]
    assert any(transform(g, h) != transform(h, g) for g in group for h in group)
    # This control-to-permutation table is not a homomorphism.
    shears = [group[j] for j in (3, 1, 5, 1, 4, 0, 2, 5)]
    tests = perturbations = columns = 0
    stabilizers = set()
    for y in range(16):
        for r in range(16):
            base = tuple((((y >> u) & 1) << 1) | ((r >> u) & 1) for u in range(4))
            orbit = sorted({transform(base, g) for g in group})
            stabilizers.add(sum(transform(base, g) == base for g in group))
            columns += packed_orthogonalization(orbit, group)
            qstar = max(agreement(base, transform(base, g, 1)) for g in group)
            assert qstar < 4
            word = (y + 3*r) % 8
            charts = [transform(base, g, (s & word).bit_count() % 2)
                      for s, g in enumerate(shears)]
            actual = list(charts)
            actual[1] = (charts[1][0] + 4,) + charts[1][1:]
            for s in range(8):
                for i in range(3):
                    other = s ^ (1 << i)
                    t = (word >> i) & 1
                    ideal = [max(agreement(charts[s], transform(charts[other], g, b))
                                 for g in group) for b in (0, 1)]
                    assert ideal[t] == 4 and ideal[1 ^ t] == qstar
                    tests += 1
                    for b in (0, 1):
                        measured = max(agreement(actual[s], transform(actual[other], g, b))
                                       for g in group)
                        defects = int(s == 1) + int(other == 1)
                        assert abs(measured - ideal[b]) <= defects
                        perturbations += 1
    assert stabilizers == {1, 2, 6}
    return columns, tests, perturbations


def block_action(word, group_element):
    result = 0
    for j, exponent in enumerate(group_element):
        a, b = word >> (2*j) & 1, word >> (2*j+1) & 1
        for _ in range(exponent):
            a, b = b, a ^ b
        result |= (a | (b << 1)) << (2*j)
    return result


def binary_shift_controls():
    tested = 0
    for r in (1, 2, 3):
        domain = range(4**r)
        for g in product(range(3), repeat=r):
            moved_blocks = sum(x != 0 for x in g)
            values = [block_action(u, g) for u in domain]
            assert len(set(values)) == len(values)
            assert agreement(values, domain) == 4**(r-moved_blocks)
            if moved_blocks == r:
                for v in domain:
                    assert sum(z == (u ^ v) for u, z in enumerate(values)) == 1
                    tested += 1
    return tested


if __name__ == "__main__":
    print("Packed orbit columns, exact orientation tests, perturbed orientations:",
          *noncommuting_controls())
    print("Equal-range programs with exponentially weak XOR matching:", binary_shift_controls())
