"""Sparse tests on the genuine growing paired observations, without printing Q^6 cells."""

from collections import Counter
from functools import reduce
from operator import xor

from cyclic_quotient_descent import irreducible
from rechecking_the_cubic_encoder_after_a_tentative_sat_pin import Pigeons
from witness_pencils import gf_mul, rank


J = 63366
M = 54
Q = 1 << M
L = Q >> 6
U = (L - J) // 2
F = Q | (1 << (M // 2)) | 1


def power(a, n, f=F):
    t = 1
    while n:
        if n & 1:
            t = gf_mul(t, a, f)
        a = gf_mul(a, a, f)
        n >>= 1
    return t


def degree(a):
    b = a
    for d in range(1, M + 1):
        b = gf_mul(b, b, F)
        if a == b:
            return d
    raise AssertionError("field closure failed")


def scalar(a, support):
    return reduce(xor, (power(a, i) for i in support), 0)


def direction(n):
    # The two low dummy pairs and their 256th powers as functions on this field.
    assert n % 2 == 0 and Q >> 18 <= n < Q >> 17
    return tuple(t + e for t in (n, n + (Q >> 8), 256*n, 256*(n+1)) for e in (0, 1))


def dot(x, mask):
    return (x & mask).bit_count() & 1


def row(a, mask, width=2*M):
    """Slopes of the scalar factor on the first width independent choices."""
    b = gf_mul(power(a, J), 1 ^ a, F)
    step = power(a, 2)
    result = 0
    for i in range(width):
        result |= dot(b, mask) << i
        b = gf_mul(b, step, F)
    return result


def selector(a, old):
    """Use all default new choices, so their labels have even exponents."""
    assert a != 1
    prefix = 0
    for bit in reversed(old):
        prefix = gf_mul(prefix, a, F) ^ bit
    tail = gf_mul(power(a, J) ^ power(a, L), power(1 ^ power(a, 2), Q-2), F)
    return prefix ^ tail


def field_checks():
    for m in (6, 18, 54, 162):
        s = m // 2
        f = (1 << m) | (1 << s) | 1
        assert irreducible(f)
        assert power(2, 3*s, f) == 1 != power(2, s, f)
        assert all((power(1 << i, 4, f) & 1) == int(i == 0) for i in range(m))
    assert power(3, 2) == 5 and degree(9) == 18
    assert all(degree(a) == M for a in (3, 5, 7, 11))
    assert rank([row(a, 1) for a in (3, 5)]) == 2
    assert all(rank([row(a, 1 << j) for j in range(M)]) == M for a in (3, 7, 11))
    # Two columns of the difference cannot stay in one binary line.
    together = 0
    for a in range(256):
        p = power(a, 4) ^ a
        r = power(a, 8) ^ power(a, 2)
        assert r == power(p, 2)
        together += rank([p, r]) == 2
    assert together == 254
    # For a rank-one difference even the first 2m coordinates suffice here.
    x, y = row(11, 2), row(3, 4)
    c = Counter()
    for a in range(256):
        if degree(a) == M:
            w = row(a, 1)
            c[min(w, w ^ x, w ^ y, w ^ x ^ y)] += 1
    assert max(c.values()) <= 4*M
    print("degrees", 6, 18, 54, 162, "independent", together,
          "full points", sum(c.values()), "maximum coset count", max(c.values()))


def compare():
    assert L == J + 2*U and U >= 2*M
    lo, hi = Q >> 18, Q >> 17
    assert J <= lo < hi < 256*lo < 256*hi < lo + (Q >> 8) < hi + (Q >> 8) < L
    v = [direction(lo + 2*i) for i in range(3)]
    assert len(set().union(*v)) == 24
    for a in range(256):
        for support in v:
            h = scalar(a, support[:4])
            assert scalar(a, support[4:]) == power(h, 256)
            assert scalar(a, support) & 1 == 0

    tests = [(11, 2), (3, 4), (7, 32), (7, 33)]
    table = [sum(dot(scalar(a, t), mask) << j for j, t in enumerate(v))
             for a, mask in tests]
    assert table == [1, 2, 4, 4]
    slopes = [row(a, mask) for a, mask in tests]
    assert rank(slopes[:2] + [slopes[2] ^ slopes[3]]) == 3
    # Only eight input choices are needed to realize the three independent bits.
    span = {0: 0}
    for i in range(2*M):
        col = sum(((w >> i) & 1) << j for j, w in enumerate(slopes))
        span.update({b ^ col: u ^ (1 << i) for b, u in span.items()})
    assert len(span) >= 8
    print("L", L, "directions", (hi-lo)//2, "first three on x,y,z,z'", table)
    for forced in (0, 1):
        p = Pigeons(forced)
        values = p.genuine()
        old = [int(all(values[k] == bit for k, bit in t.items())) for t in p.labels()]
        assert len(old) == J and sum(old) == p.n + len(p.rows)
        origin = sum(dot(selector(a, old), mask) << j for j, (a, mask) in enumerate(tests))
        seen = set()
        for b, choices in span.items():
            actual = origin ^ b
            if actual & 3 != 3:
                continue
            support = [J+2*i+t for i in range(2*M) if choices >> i & 1 for t in (0, 1)]
            assert all(dot(scalar(a, support), mask) == (b >> j & 1)
                       for j, (a, mask) in enumerate(tests))
            difference = 0
            for corner in range(8):
                x, y, z, zp = [(actual >> i & 1) ^ dot(corner, t)
                               for i, t in enumerate(table)]
                difference ^= x*y*(z + 2*zp)
            assert difference == 3
            pair = actual >> 2
            equal = pair in (0, 3)
            changed = pair ^ difference
            assert (changed in (pair, (pair >> 1) + 2*(pair & 1))) == (not equal)
            seen.add(equal)
        assert seen == {False, True}
        print("prescribed sign", forced, "both equal and unequal pairs witnessed")


if __name__ == "__main__":
    field_checks()
    compare()
