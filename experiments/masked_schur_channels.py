"""Exact dyadic controls for the masked Schur channel and its one-use tester."""

from collections import Counter
from itertools import product

from masked_torus_holonomies import (
    IDENTITY, Torus, charges, install, projectors, trace_product,
)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def reflection_columns(terms):
    # Pauli coefficient dictionaries use denominator 16. Return 16 S e_j.
    columns = []
    for j in range(4):
        column = [16 * (i == j) for i in range(4)]
        for (x, z, phase), coeff in terms.items():
            assert phase % 2 == 0
            sign = (-1) ** (phase // 2 + (z & j).bit_count())
            column[j ^ x] -= 2 * coeff * sign
        columns.append(tuple(column))
    return tuple(columns)


def routed_reflections():
    torus = Torus(4)
    ops, _ = install(torus)
    parity = charges(torus, ops)
    zero = reflection_columns({})
    labels = {zero: {}}
    gates = 0
    for v, odd in parity.items():
        terms = projectors(torus, ops, v)
        masks = [m for m in range(16) if m.bit_count() % 2 == odd]
        # All tuples, then the four disjoint sums recovering incident edges.
        groups = [masks] + [[m for m in masks if m >> j & 1] for j in range(4)]
        for group in groups:
            partial = Counter()
            for mask in group:
                old = reflection_columns(partial)
                atom = reflection_columns(terms[mask])
                partial.update(terms[mask])
                new = reflection_columns(partial)
                for j in range(4):
                    assert all(old[j][i] + atom[j][i] == new[j][i] + zero[j][i]
                               for i in range(4))
                labels[atom] = terms[mask]
                labels[new] = dict(partial)
                gates += 1
    for cols, terms in labels.items():
        for i, j in product(range(4), repeat=2):
            assert dot(cols[i], cols[j]) == 256 * (i == j)
        for other, other_terms in labels.items():
            trace = (256 - 32 * (terms.get(IDENTITY, 0) + other_terms.get(IDENTITY, 0))
                     + 4 * trace_product(terms, other_terms))
            assert sum(dot(a, b) for a, b in zip(cols, other)) == 4 * trace
    vectors = {tuple(x / 16 for x in col) for cols in labels for col in cols}
    return gates, len(labels) ** 2, sorted(vectors)


# All complex operations below are exact on the small dyadic matrix entries.
def mm(a, b):
    return tuple(sum(a[2*i+k] * b[2*k+j] for k in range(2))
                 for i, j in product(range(2), repeat=2))


def adjoint(a):
    return tuple(a[2*j+i].conjugate() for i, j in product(range(2), repeat=2))


def quat(q):
    a, b, c, d = q
    return (a+1j*b, c+1j*d, -c+1j*d, a-1j*b)


def twirl(vectors):
    identity = (1, 0, 0, 1)
    paulis = (identity, (0, 1, 1, 0), (0, -1j, 1j, 0), (1, 0, 0, -1))
    units = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    count = 0
    for p, q in product(vectors, repeat=2):
        u, v = quat(p), quat(q)
        assert mm(u, adjoint(u)) == identity
        uv = mm(u, adjoint(v))
        assert (uv[0] + uv[3]) / 2 == dot(p, q)
        for x in units:
            branches = []
            for right, left in product(paulis, repeat=2):
                a = mm(mm(left, u), right)
                b = mm(mm(left, v), right)
                branches.append(mm(mm(a, x), adjoint(b)))
            mean = tuple(sum(c)/16 for c in zip(*branches))
            scalar = dot(p, q) * (x[0]+x[3])/2
            assert mean == (scalar, 0, 0, scalar)
            count += 1
    return count


def abs_squared(z):
    return z.real * z.real + z.imag * z.imag


def row_tests():
    dimension = 4
    matrices = [
        [[int(i == j) for j in range(4)] for i in range(4)],
        [[int(i == (j+1) % 4) for j in range(4)] for i in range(4)],
        [[(1j)**i * (-1)**((i & j).bit_count()) / 2 for j in range(4)]
         for i in range(4)],
    ]
    count = 0
    for matrix in matrices:
        diag = [matrix[i][i] for i in range(dimension)]
        phases = [z/abs(z) if z else 1 for z in diag]
        for signs in [(1, 1), (1, 1, -1, -1)]:
            size = len(signs)
            for labels in product(range(dimension), repeat=size):
                # Actual output amplitudes in every reference slot, unnormalized.
                columns = [[matrix[i][j] for i in range(dimension)] for j in labels]
                leakage = sum(abs_squared(col[i]) for col, j in zip(columns, labels)
                              for i in range(dimension) if i != j) / size
                projection = abs_squared(sum(b*col[j] for b, col, j
                                     in zip(signs, columns, labels))/size)
                row_rejection = (sum(1-abs_squared(diag[j]) for j in labels)/size
                                 + abs_squared(sum(b*diag[j] for b, j in zip(signs, labels))/size))
                assert leakage + projection == row_rejection
                defect = abs_squared(sum(b*phases[j] for b, j in zip(signs, labels))/size)
                assert defect <= 2*row_rejection
                count += 1
    return count


if __name__ == '__main__':
    gates, pairs, vectors = routed_reflections()
    print('Disjoint additions and ordered reflection trace pairs:', gates, pairs)
    print('Quaternion vectors and exact twirled matrix units:', len(vectors), twirl(vectors))
    print('One-use tester rows:', row_tests())
