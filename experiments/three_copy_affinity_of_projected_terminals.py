"""Exact checks for three visible copies with ordinary hidden-site marginals."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

from complementary_minors_after_summing_private_sites import BINARY, binary_minor


def independent(columns):
    pivots = {}
    for column in columns:
        while column:
            bit = column.bit_length()
            if bit not in pivots:
                pivots[bit] = column
                break
            column ^= pivots[bit]
        else:
            return False
    return True


def cubic_coefficients(rows, sites, activities, twist):
    """Enumerate three visible columns and one column for each hidden pair."""
    hidden = [i for i in range(len(rows)) if i not in sites]
    pairs = [(1 << i, row) for i, row in enumerate(rows)]
    pairs = [pair[::-1] if twist >> i & 1 else pair for i, pair in enumerate(pairs)]
    visible = [(i, b) for b in (0, 1) for i in sites]
    base = {}
    for triple in combinations(range(6), 3):
        labels = [visible[j] for j in triple]
        columns = [pairs[i][b] for i, b in labels]
        base[sum(1 << j for j in triple)] = (columns, prod(activities[i][b] for i, b in labels))
    cubic = dict.fromkeys(base, 0)
    for bits in product(range(2), repeat=len(hidden)):
        weight = prod(activities[i][b] for i, b in zip(hidden, bits))
        if not weight:
            continue
        columns = [pairs[i][b] for i, b in zip(hidden, bits)]
        for mask, (visible_columns, factor) in base.items():
            if independent(columns + visible_columns):
                cubic[mask] += weight * factor
    return cubic


def ordinary_table(rows, sites, activities, twist):
    """Independent calculation from binary principal minors of complete words."""
    table = [0] * (1 << len(sites))
    for word in range(1 << len(rows)):
        if binary_minor(rows, word ^ twist):
            key = sum(((word >> i) & 1) << j for j, i in enumerate(sites))
            table[key] += prod(pair[(word >> i) & 1] for i, pair in enumerate(activities))
    return table


def check_cubic(rows, sites, activities, twist):
    cubic = cubic_coefficients(rows, sites, activities, twist)
    table = ordinary_table(rows, sites, activities, twist)
    assert table == [cubic[(word ^ 7) | (word << 3)] for word in range(8)]
    for mask, value in cubic.items():
        dual = 63 ^ (((mask & 7) << 3) | (mask >> 3))
        assert value == cubic[dual]
    layers = [sum(value for mask, value in cubic.items() if (mask >> 3).bit_count() == j)
              for j in range(4)]
    a, first, second, b = layers
    assert first**2 >= 3*a*second and second**2 >= 3*b*first
    assert first**3 >= 27*a*a*b
    for i, j in combinations(range(3), 2):
        k = 3-i-j
        off = cubic[(7 ^ (1 << i)) | (1 << (3+j))]
        p = a * table[7 ^ (1 << k)]
        r = table[1 << i] * table[1 << j]
        # Equivalent to the nonpositive determinant of the four-column Hessian.
        assert (off*off-p-r)**2 <= 4*p*r
    total = sum(table)
    # (sqrt(a)+sqrt(b))^2/(2*total) <= 31/32, checked without roots.
    surplus = 31*total - 16*(a+b)
    assert surplus >= 0 and surplus**2 >= 32**2*a*b
    return table


def symmetric_rows(n, code):
    rows = [0] * n
    for i in range(n):
        for j in range(i, n):
            if code & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            code >>= 1
    return tuple(rows)


def check_many_cubics():
    rng = Random(372019)
    count = 0
    balanced = [(1, 36), (2, 18), (3, 12), (4, 9), (6, 6), (12, 3), (18, 2), (36, 1)]
    for n in range(3, 11):
        size = n*(n+1)//2
        codes = range(1 << size) if n <= 4 else [rng.getrandbits(size) for _ in range(20)]
        for code in codes:
            rows = symmetric_rows(n, code)
            sites = rng.sample(range(n), 3)
            activities = [rng.choice(balanced) if i in sites else
                          (rng.randrange(1, 6), rng.randrange(1, 6)) for i in range(n)]
            if n >= 5 and code % 3 == 0:
                pin = next(i for i in range(n) if i not in sites)
                activities[pin] = rng.choice([(0, 1), (1, 0)])
            check_cubic(rows, sites, activities, rng.getrandbits(n))
            count += 1
    table = check_cubic(BINARY, range(3), [(1, 1)]*7, 0)
    assert table == [12, 8, 12, 8, 8, 4, 8, 12]
    print(f"Checked {count} weighted cubics and the seven-site table {table}.")


FEASIBLE_TYPES = tuple(s for s in range(128) if binary_minor(BINARY, s))
COPIES = (4, 4, 4, 3, 3, 3, 3)


def type_polynomial(values):
    return sum(prod(value for i, value in enumerate(values) if s >> i & 1)
               for s in FEASIBLE_TYPES)


def leaf_lift(types):
    n = len(types)
    bank = [sum(((BINARY[t] >> u) & 1) << j for j, u in enumerate(types)) for t in types]
    return tuple(1 << (n+i) for i in range(n)) + tuple(
        (1 << i) | (row << n) for i, row in enumerate(bank))


def check_nonstable_projection():
    # z_1,...,z_5 = (1-32i)/32, z_6 = 1/32. Clear 32^6 from F_7.
    linear = [[0, 0], [0, 0]]
    for word in FEASIBLE_TYPES:
        real, imag = 1, 0
        for _ in range((word & 62).bit_count()):
            real, imag = real+32*imag, imag-32*real
        scale = 32**(6-(word >> 1).bit_count())
        linear[word & 1][0] += real*scale
        linear[word & 1][1] += imag*scale
    (a, b), (c, d) = linear
    assert linear == [[-4721172352, 2070035456], [1774846049, 2676181856]]
    # z_0 = -(a+bi)/(c+di). Each visible coordinate in type t receives
    # x = 11*COPIES[t]/z_t - 1, so its real part must be positive.
    assert -11*COPIES[0]*(c*a+d*b) > a*a+b*b
    assert all(11*m*32 > 1025 for m in COPIES[1:6])
    assert 11*COPIES[6]*32 > 1


def check_leaf_family():
    # Test repeated types, principal-minor leaf elimination and the normalizer.
    for types in [(0, 2, 0, 5, 4, 2), tuple(range(7))]:
        n = len(types)
        table = ordinary_table(leaf_lift(types), range(n), [(1, 1)]*(2*n), 0)
        by_type = [types.count(t) for t in range(7)]
        assert sum(table) == 2**n * type_polynomial([Fraction(c, 2) for c in by_type])
        for word, weight in enumerate(table):
            remaining = [sum(t == u and not (word >> i & 1) for i, u in enumerate(types))
                         for t in range(7)]
            assert weight == type_polynomial(remaining)
        if n == 6:
            code = (0, 7, 56, 63)
            moment = Fraction(sum(table), 16) * sum(Fraction(1, table[c]) for c in code)
            assert moment >= Fraction(32, 31)**2
    for k in (1, 2, 4, 8, 16):
        normalizer = 2**(24*k)*type_polynomial([Fraction(k*c, 2) for c in COPIES])
        masses = [type_polynomial([(k-j)*c for c in COPIES]) for j in range(k+1)]
        moment = normalizer * sum(Fraction(comb(k, j), m) for j, m in enumerate(masses)) / 4**k
        assert moment >= Fraction(2**(23*k), 128)
        assert moment >= Fraction(32, 31)**k
        print(f"k={k:2d}  C(clean)/2^(23k) = {float(moment / 2**(23*k)):.7f}")


def check_shared_bit_control():
    for k in (1, 2, 4, 8, 16):
        p = Fraction(1, 24*k)
        block = [(p**h*(1-p)**(24-h) + p**(24-h)*(1-p)**h)/2 for h in range(25)]
        assert sum(comb(24, h)*w for h, w in enumerate(block)) == 1
        assert block[12] == (p*(1-p))**12
        moment = ((1/block[0] + 1/block[-1])/4)**k
        assert moment == 1 / ((1-p)**24 + p**24)**k and 2 < moment < 3


if __name__ == "__main__":
    check_many_cubics()
    check_nonstable_projection()
    check_leaf_family()
    check_shared_bit_control()
    assert 32**23 > 2*31**23 and Fraction(6624, 2**95) < Fraction(1, 23*24)
