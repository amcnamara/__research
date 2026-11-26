"""Stream the restricted residue over subsets, with formal unit-pivot regularization."""

from itertools import product
from random import Random


def polynomial_product(a, b):
    """Carryless multiplication of binary polynomial bit strings."""
    out = 0
    while b:
        bit = b & -b
        out ^= a << (bit.bit_length() - 1)
        b ^= bit
    return out


class TruncatedRing:
    """Binary polynomials in x, t and u, truncated separately in each variable."""

    def __init__(self, surplus, rank, x_degree):
        self.surplus = surplus
        self.rank = rank
        self.x_degree = x_degree
        # Padding prevents terms discarded in one variable from spilling into the next.
        self.t_stride = 2 * surplus + 1
        self.x_stride = self.t_stride * (2 * rank + 1)
        self.mask = sum(
            ((1 << (surplus + 1)) - 1) << (self.x_stride * x + self.t_stride * t)
            for x in range(x_degree + 1)
            for t in range(rank + 1)
        )
        self.u = 2 if surplus else 0
        self.t = (1 << self.t_stride) if rank else 0

    def lift(self, scalar):
        return sum(((scalar >> i) & 1) << (i * self.x_stride)
                   for i in range(scalar.bit_length()))

    def times(self, a, b):
        return polynomial_product(a, b) & self.mask

    def product(self, values):
        out = 1
        for value in values:
            out = self.times(out, value)
        return out

    def unit_inverse(self, a):
        # Here a=1 mod (t,u), including over the polynomial coefficient ring.
        power = 1
        result = 1
        for _ in range(self.rank + self.surplus):
            power = self.times(power, a ^ 1)
            result ^= power
        assert self.times(a, result) == 1
        return result

    def top_u(self, a):
        return [
            sum(((a >> (self.x_stride * x + self.t_stride * t + self.surplus)) & 1) << x
                for x in range(self.x_degree + 1))
            for t in range(self.rank + 1)
        ]


def xor_of(values):
    out = 0
    for x in values:
        out ^= x
    return out


def unit_determinant(matrix, ring):
    """All leading pivots have constant one modulo (t,u)."""
    result = 1
    for j, row in enumerate(matrix):
        pivot = row[j]
        result = ring.times(result, pivot)
        inverse = ring.unit_inverse(pivot)
        for later in matrix[j + 1:]:
            if later[j]:
                factor = ring.times(later[j], inverse)
                for col in range(j, len(row)):
                    later[col] ^= ring.times(factor, row[col])
    return result


def streamed(rows, constants, rank):
    m = len(rows)
    surplus = m - rank
    d = max((x.bit_length() - 1 for row, c in zip(rows, constants)
             for x in [*row, c]), default=0)
    ring = TruncatedRing(surplus, rank, m * max(d, 0))
    a = [[ring.lift(x) for x in row] for row in rows]
    c = [ring.lift(x) for x in constants]
    # y_i+t L_i in the first rank positions, with the remaining forms left alone.
    for i in range(rank):
        a[i] = [ring.times(ring.t, x) ^ int(i == j) for j, x in enumerate(a[i])]
        c[i] = ring.times(ring.t, c[i])

    def solve_top(rhs):
        # Inverse of I+t A_top^T, applied by the finite geometric sum.
        vector = rhs
        result = rhs[:]
        for _ in range(rank):
            vector = [xor_of(ring.times(a[i][j] ^ int(i == j), vector[i])
                             for i in range(rank)) for j in range(rank)]
            result = [x ^ y for x, y in zip(result, vector)]
        return result

    coefficients = [0] * (rank + 1)
    for subset in range(1 << surplus):
        tail = [ring.u if subset & (1 << j) else 0 for j in range(surplus)]
        z = [0] * m
        for _ in range(surplus + 1):
            rhs = []
            for j in range(rank):
                products = [ring.times(a[i][j], z[i]) for i in range(m)]
                nonlinear = ring.product(value ^ 1 for value in products) ^ 1 ^ xor_of(products)
                rhs.append(nonlinear ^ xor_of(ring.times(a[rank + i][j], value)
                                               for i, value in enumerate(tail)))
            z = solve_top(rhs) + tail

        jac = [
            [ring.times(a[i][j], ring.product(1 ^ ring.times(a[h][j], z[h])
                                              for h in range(m) if h != i))
             for i in range(rank)] for j in range(rank)
        ]
        weight = ring.product(1 ^ ring.times(ci, zi) for ci, zi in zip(c, z))
        result = ring.top_u(ring.times(weight, unit_determinant(jac, ring)))
        coefficients = [x ^ y for x, y in zip(coefficients, result)]
    return coefficients


def direct(rows, constants, rank):
    # Independent ordinary polynomial multiplication. No nilpotent substitution or determinant.
    total = [0] * (rank + 1)
    for bits in product(range(2), repeat=rank):
        current = [1]
        for i, (row, c) in enumerate(zip(rows, constants)):
            value = c ^ xor_of(a for bit, a in zip(bits, row) if bit)
            if i < rank:
                new = [0] * (len(current) + 1)
                for j, old in enumerate(current):
                    if bits[i]:
                        new[j] ^= old
                    new[j + 1] ^= polynomial_product(value, old)
                current = new
            else:
                current = [polynomial_product(old, value) for old in current]
        total = [a ^ b for a, b in zip(total, current)]
    return total


def singular_constant_block(rows, rank):
    basis = {}
    for row in rows[:rank]:
        vector = sum((x & 1) << j for j, x in enumerate(row))
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis) < rank


def verify(rows, constants, rank):
    assert streamed(rows, constants, rank) == direct(rows, constants, rank)
    return singular_constant_block(rows, rank)


def main():
    checked = singular = 0
    for r, m in ((0, 0), (0, 3), (1, 1), (1, 3), (2, 2), (2, 3)):
        for data in product(range(2), repeat=m * (r + 1)):
            forms = [data[i * (r + 1):(i + 1) * (r + 1)] for i in range(m)]
            singular += verify([row[1:] for row in forms], [row[0] for row in forms], r)
            checked += 1
    print(f'{checked} exhaustive GF(2) inputs, including {singular} singular blocks')

    rng = Random(2101)
    for field, scalar_bound in [('GF(2)', 2), ('GF(2)[x], coefficient degrees up to 3', 16)]:
        checked = singular = 0
        for r in range(5):
            for surplus in range(4):
                for _ in range(2):
                    a = [[rng.randrange(scalar_bound) for _ in range(r)] for _ in range(r + surplus)]
                    c = [rng.randrange(scalar_bound) for _ in a]
                    singular += verify(a, c, r)
                    checked += 1
        print(f'{checked} seeded {field} inputs, including {singular} singular at x=0')


if __name__ == '__main__':
    main()
