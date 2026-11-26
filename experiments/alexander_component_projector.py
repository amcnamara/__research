"""Evaluate the divided-difference projector on the K11n42 Wirtinger diagram."""

from itertools import product
from random import Random


ONE = (1, 0, 0, 1)
BASIS = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
# (incoming under arc, over arc, outgoing under arc, conjugation sign).
# Number arcs by the increasing segments between consecutive lower crossings
# in the Knot Atlas K11n42 planar diagram (see the accompanying note).
CROSSINGS = (
    (1, 0, 2, 1), (3, 1, 4, 1), (6, 2, 7, -1), (0, 3, 1, 1),
    (4, 9, 5, -1), (5, 10, 6, 1), (2, 7, 3, -1), (7, 5, 8, -1),
    (8, 0, 9, -1), (9, 7, 10, 1), (10, 8, 0, -1),
)


def multiply(x, y, modulus):
    return tuple(sum(x[2*i+h] * y[2*h+j] for h in range(2)) % modulus
                 for i in range(2) for j in range(2))


def inverse(x, modulus):
    a, b, c, d = x
    scale = pow((a*d-b*c) % modulus, -1, modulus)
    return tuple(v * scale % modulus for v in (d, -b, -c, a))


def difference(x, y, modulus):
    return tuple((a-b) % modulus for a, b in zip(x, y))


def determinant(matrix):
    """Fraction-free elimination on integer representatives also handles composite rings."""
    a = [row[:] for row in matrix]
    n = len(a)
    previous = sign = 1
    for col in range(n-1):
        if not a[col][col]:
            row = next((i for i in range(col+1, n) if a[i][col]), None)
            if row is None:
                return 0
            a[row], a[col] = a[col], a[row]
            sign *= -1
        pivot = a[col][col]
        for i in range(col+1, n):
            for j in range(col+1, n):
                a[i][j] = (pivot*a[i][j] - a[i][col]*a[col][j]) // previous
        previous = pivot
    return sign * a[-1][-1]


def telescope(crossings, matrices, modulus):
    m = matrices[0]
    m_inv = inverse(m, modulus)
    matrix = []
    residues = []
    for a, b, c, sign in crossings:
        letters = ((b, sign), (a, 1), (b, -sign), (c, -1))
        blocks = [[0] * (4*(len(matrices)-1)) for _ in range(4)]
        suffix = ONE
        suffixes = []
        for _, direction in reversed(letters):
            suffixes.append(suffix)
            suffix = multiply(m if direction > 0 else m_inv, suffix, modulus)
        prefix = ONE
        for (j, direction), suffix in zip(letters, reversed(suffixes)):
            letter = matrices[j] if direction > 0 else inverse(matrices[j], modulus)
            updated_prefix = multiply(prefix, letter, modulus)
            left = prefix if direction > 0 else updated_prefix
            right = multiply(m, suffix, modulus) if direction > 0 else suffix
            if j:
                for k, unit in enumerate(BASIS):
                    value = multiply(multiply(left, unit, modulus), right, modulus)
                    for i, entry in enumerate(value):
                        col = 4*(j-1)+k
                        blocks[i][col] = (blocks[i][col]+direction*entry) % modulus
            prefix = updated_prefix
        matrix.extend(blocks)
        residues.extend(difference(prefix, ONE, modulus))
    delta = [entry for x in matrices[1:]
             for entry in difference(multiply(x, m_inv, modulus), ONE, modulus)]
    assert [sum(a*b for a, b in zip(row, delta)) % modulus
            for row in matrix] == residues
    return matrix, residues


def conjugate(x, y, sign, modulus):
    left, right = y, inverse(y, modulus)
    if sign < 0:
        left, right = right, left
    return multiply(multiply(left, x, modulus), right, modulus)


def fixed_meridian_samples():
    modulus = 5
    elements = [a for a in product(range(modulus), repeat=4)
                if (a[0]*a[3]-a[1]*a[2]) % modulus == 1]
    classes = {tuple(sorted({conjugate(x, y, 1, modulus) for y in elements}))
               for x in elements}
    # Arc 0, 3, 8 prescribe the rest by these actual diagram crossings.
    propagation = ((0,3,1,1), (1,0,2,1), (3,1,4,1), (8,0,9,-1),
                   (4,9,5,-1), (8,5,7,1), (7,2,6,1), (9,7,10,1))
    cyclic = extra = full_cyclic = full_extra = 0
    noncyclic_example = None
    for orbit in sorted(classes):
        for j, k in product(orbit, repeat=2):
            matrices = [None] * 11
            matrices[0], matrices[3], matrices[8] = orbit[0], j, k
            for a, b, c, sign in propagation:
                matrices[c] = conjugate(matrices[a], matrices[b], sign, modulus)
            if any(conjugate(matrices[a], matrices[b], sign, modulus) != matrices[c]
                   for a, b, c, sign in CROSSINGS):
                continue
            coeff, residue = telescope(CROSSINGS[:-1], matrices, modulus)
            assert not any(residue)
            is_cyclic = len(set(matrices)) == 1
            assert determinant(coeff) % modulus == int(is_cyclic)
            if is_cyclic:
                cyclic += 1
                full_cyclic += len(orbit)
            else:
                extra += 1
                full_extra += len(orbit)
                noncyclic_example = matrices
    assert (cyclic, extra, full_cyclic, full_extra) == (9, 12, 120, 240)
    return noncyclic_example


def check_extension_spectrum():
    # In F8 = F2[z]/(z^3+z+1), z itself has order 7.
    def scalar_mul(a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            a <<= 1
            if a & 8:
                a ^= 11
            b >>= 1
        return value

    def mat_mul(x, y):
        return tuple(scalar_mul(x[2*i], y[j]) ^ scalar_mul(x[2*i+1], y[2+j])
                     for i in range(2) for j in range(2))

    def power(x, k):
        out = ONE
        for _ in range(k):
            out = mat_mul(out, x)
        return out

    zeta = 2
    zeta_inv = next(n for n in range(1,8) if scalar_mul(n, zeta) == 1)
    trace = zeta ^ zeta_inv
    z = (0, 1, 1, trace)
    u = (1, trace ^ 1, 0, 1)
    x = mat_mul(u, power(z, 6))
    y = power(z, pow(-2, -1, 7))
    assert x != ONE and power(x, 3) == ONE
    assert y != ONE and power(y, 7) == ONE
    assert u != ONE and power(u, 2) == ONE
    assert mat_mul(x, power(y, 5)) == u and mat_mul(x, y) != mat_mul(y, x)
    assert all((pow(4, i, 7) in (1, 6)) == (i % 3 == 0) for i in range(1,61))


def check_pretzel():
    # F64 with primitive z satisfying z^6+z+1 = 0.
    def mul(a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            a <<= 1
            if a & 64:
                a ^= 67
            b >>= 1
        return value

    def power(a, k):
        out = 1
        for _ in range(k):
            out = mul(out, a)
        return out

    def mm(x, y):
        return tuple(mul(x[2*i], y[j]) ^ mul(x[2*i+1], y[2+j])
                     for i in range(2) for j in range(2))

    def mpower(x, k):
        out = ONE
        for _ in range(k):
            out = mm(out, x)
        return out

    # Trace t means the companion matrix has characteristic polynomial T^2+tT+1.
    traces = {}
    for order in (3,5,7):
        traces[order] = next(t for t in range(1,64)
                             if mpower((0,1,1,t), order) == ONE)
    d12, d23, d31 = (power(traces[i], 32) for i in (3,5,7))
    def transvection(u, v):
        return (1 ^ mul(u,v), mul(u,u), mul(v,v), 1 ^ mul(u,v))
    a = transvection(1,0)
    b = transvection(0,d12)
    c = transvection(mul(d23,power(d12,62)), d31)
    assert len({a,b,c}) == 3
    for color in (a,b,c):
        assert color != ONE and mm(color,color) == ONE
    for left, right, exp in ((a,b,-3),(b,c,5),(c,a,7)):
        g = mm(left,right)
        assert g != ONE and mpower(g,abs(exp)) == ONE
        actual_left, actual_right = left,right
        for _ in range(abs(exp)):
            if exp > 0:
                actual_left, actual_right = actual_right, mm(mm(actual_right, actual_left), actual_right)
            else:
                actual_left, actual_right = mm(mm(actual_left, actual_right), actual_left), actual_left
        assert (actual_left, actual_right) == (left, right)


def main():
    matrices = fixed_meridian_samples()
    # A connected-ring-only 0/1 test could pass fields but miss the actual idempotent.
    cyclic = (2, 1, 1, 1)
    mixed = [tuple((21*a + 15*b) % 35 for a, b in zip(x, cyclic)) for x in matrices]
    coeff, residue = telescope(CROSSINGS[:-1], mixed, 35)
    assert not any(residue) and determinant(coeff) % 35 == 15
    assert 15*15 % 35 == 15
    rng = Random(915)
    for modulus in (5, 25, 35):
        for _ in range(6):
            sample = []
            for _ in range(11):
                b, c = rng.randrange(modulus), rng.randrange(modulus)
                sample.append(((1+b*c) % modulus, b, c, 1))
            telescope(CROSSINGS[:-1], sample, modulus)
        cyclic_sample = [sample[0]]*11
        coeff, residue = telescope(CROSSINGS[:-1], cyclic_sample, modulus)
        assert not any(residue) and determinant(coeff) % modulus == 1
    trefoil = ((0, 1, 2, 1), (1, 2, 0, 1))
    coeff, residue = telescope(trefoil, [(3,0,0,1)]*3, 7)
    assert not any(residue) and determinant(coeff) % 7 == 0
    check_pretzel()
    print("P(-3,5,7): three explicit F64 transvections satisfy the full pretzel crossings")
    check_extension_spectrum()
    print('T(3,7): explicit F8 parabolic coloring checked; extension pattern through degree 60')
    print('K11n42 into SL2(F5): 120 cyclic and 240 noncyclic maps by conjugacy; '
          '21 representative determinants checked')
    print('mixed projector = 15 modulo 35; 18 off-shell telescoping identities; '
          '3 cyclic controls and nonunit-Alexander trefoil control passed')


if __name__ == '__main__':
    main()
