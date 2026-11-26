"""Compare the square-zero inverse/Jacobian contraction with direct Boolean summation."""
from functools import reduce
from itertools import permutations, product
from operator import xor
from random import Random

from product_curve import mul, power


def times(a, b):
    # Subset coordinates in the truncated commutative ring over GF(64).
    out = [0] * len(a)
    for i, left in enumerate(a):
        for j, right in enumerate(b):
            if left and right and not (i & j):
                out[i | j] ^= mul(left, right)
    return out


def add(a, b):
    return [x ^ y for x, y in zip(a, b)]


def scale(row, a):
    return [mul(v, a) for v in row]


def inverse(matrix):
    n = len(matrix)
    aug = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for i in range(n):
        p = next((j for j in range(i, n) if aug[j][i]), None)
        if p is None:
            return None
        aug[i], aug[p] = aug[p], aug[i]
        aug[i] = scale(aug[i], power(aug[i][i], 62))
        for j in range(n):
            if i != j:
                aug[j] = add(aug[j], scale(aug[i], aug[j][i]))
    return [row[n:] for row in aug]


def residue(rows, constants, r):
    m = len(rows)
    delta = m - r
    size = 1 << delta
    zero = [0] * size
    one = [1] + [0] * (size-1)
    jac0 = [[rows[i][j] for i in range(m)] for j in range(r)]
    jac0 += [[int(i == j) for i in range(m)] for j in range(r, m)]
    inv = inverse(jac0)
    if inv is None:
        return None

    def ring_product(factors):
        return reduce(times, factors, one)

    def combine(weights, vectors):
        return reduce(add, (scale(vec, a) for vec, a in zip(vectors, weights)), zero)

    w = [zero[:] for _ in range(m)]
    for i in range(delta):
        w[r+i][1 << i] = 1

    z = [zero[:] for _ in range(m)]
    for _ in range(delta + 1):
        current = [
            add(one, ring_product(add(one, scale(z[i], rows[i][j])) for i in range(m)))
            for j in range(r)
        ] + z[r:]
        correction = [add(a, b) for a, b in zip(w, current)]
        z = [add(old, combine(weights, correction)) for old, weights in zip(z, inv)]

    jac = []
    for j in range(r):
        jac.append([
            scale(ring_product(add(one, scale(z[h], rows[h][j])) for h in range(m) if h != i), rows[i][j])
            for i in range(m)
        ])
    jac += [[scale(one, coeff) for coeff in row] for row in jac0[r:]]
    det = reduce(add, (ring_product(jac[i][k] for i,k in enumerate(perm)) for perm in permutations(range(m))), zero)
    c = ring_product(add(one, scale(zi, ci)) for zi, ci in zip(z, constants))
    return times(c, det)[-1]


def cube(rows, constants, r):
    value = 0
    for bits in product(range(2), repeat=r):
        factors = [reduce(xor, (x for x, b in zip(row, bits) if b), c) for row,c in zip(rows, constants)]
        value ^= reduce(mul, factors, 1)
    return value


def main():
    rng = Random(260311)
    complete = singular = 0
    for m in range(6):
        for r in range(m+1):
            for case in range(8):
                rows = [[rng.randrange(64) for _ in range(r)] for _ in range(m)]
                constants = [rng.randrange(64) for _ in range(m)]
                if case < 2 and r:
                    rows[0] = [0] * r
                expected = cube(rows, constants, r)
                value = residue(rows, constants, r)
                if value is None:
                    singular += 1
                    # Interpolate the degree-at-most-m polynomial in the perturbation.
                    samples = []
                    for node in range(1, m+r+2):
                        adjusted = [[a ^ (node if i == j else 0) for j,a in enumerate(row)] for i,row in enumerate(rows)]
                        val = residue(adjusted, constants, r)
                        if val is not None:
                            samples.append((node,val))
                        if len(samples) == m+1:
                            break
                    assert len(samples) == m+1
                    value = 0
                    for u, val in samples:
                        for v,_ in samples:
                            if v != u:
                                val = mul(val, mul(v, power(u ^ v, 62)))
                        value ^= val
                assert value == expected, (m,r,rows,constants,value,expected)
                complete += 1
    print(f"{complete} contractions agreed with direct summation, including {singular} singular pivot blocks")


if __name__ == "__main__":
    main()
