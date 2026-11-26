"""Finite examples and local checks for affine blocking and self-coupling."""

from itertools import product
from fractions import Fraction


def linear_table(columns):
    values = [0]
    for column in columns:
        values += [value ^ column for value in values]
    return values


def field_product(a, b, modulus, size):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & size:
            a ^= modulus
        b >>= 1
    return result


def check_spread():
    # Four slopes in GF(8)^2, using X^3 + X + 1.
    lines = [
        {s | (field_product(s, y, 0b1011, 8) << 3) for s in range(1, 8)}
        for y in range(4)
    ]
    assert len(set.union(*lines)) == 28
    tests = 0
    for columns in product(range(4), repeat=6):
        image = linear_table(columns)
        for line in lines:
            assert any(image[z] == 0 for z in line)
            tests += 1
    return tests


def check_mixed():
    first = [int(x == 0) for x in range(8)]
    second = [int(x in (0, 1, 2)) for x in range(8)]
    tests = 0
    for columns in product(range(8), repeat=3):
        image = linear_table(columns)
        for offset in range(8):
            assert any(first[x] != second[y ^ offset] for x, y in enumerate(image))
            assert any(second[x] == first[y ^ offset] for x, y in enumerate(image))
            tests += 2
    for x, y in product(range(8), repeat=2):
        assert (first[x] != second[y]) != (second[y] == first[x])
    return tests


def check_explicit():
    def quad(v):
        return ((v & (v >> 1) & 5).bit_count() % 2)

    def color(x, y):
        u, v = x >> 1, y >> 1
        if (x ^ y) & 1:
            return (v == 0) == quad(u)
        return (u == 0) != quad(v)

    assert sum(map(quad, range(16))) == 6
    for x in range(32):
        assert any(color(x, y) for y in range(32))
        for y in range(32):
            assert color(x, y) != color(y, x ^ 1)
    counts = []
    for normal in range(1, 16):
        for offset in range(2):
            zeros = {v for v in range(16)
                     if (v & normal).bit_count() % 2 == offset and not quad(v)}
            assert any(a ^ b ^ c not in zeros for a in zeros for b in zeros for c in zeros)
            counts.append(len(zeros))
    assert counts.count(4) == counts.count(6) == 15
    return len(counts)


def check_delayed():
    checked = 0
    for t, size in [(2, 4), (4, 4), (8, 2)]:
        visited = set()
        for point in product(range(size), repeat=t):
            if point in visited:
                continue
            orbit = []
            next_point = point
            while next_point not in visited:
                orbit.append(next_point)
                visited.add(next_point)
                next_point = next_point[1:] + (next_point[0] ^ 1,)
            assert next_point == point and len(orbit) == 2 * t
            for i in range(t):
                assert orbit[i] == point[i:] + tuple(a ^ 1 for a in point[:i])
            for phase in range(t):
                for start in range(2 * t):
                    bad = sum((start + j) % t == phase for j in range(t))
                    assert bad == 1
                    checked += 1
        r = 16 * t.bit_length()
        h = (t - 1) * r
        assert 2**r > 4 * t**5 * (h * (r + 1) + 2)
        assert (t - 1) * (Fraction(1, t) + Fraction(1, 2*t*(t-1))) < 1
    return checked


def check_orbits():
    size = 128
    visited = set()
    for x, y in product(range(size), repeat=2):
        if (x, y) in visited:
            continue
        orbit = set()
        point = (x, y)
        while point not in orbit:
            orbit.add(point)
            point = (point[1], point[0] ^ 1)
        assert point == (x, y) and len(orbit) == 4 and visited.isdisjoint(orbit)
        visited.update(orbit)
    assert len(visited) == size * size
    assert Fraction(2**56 + size, 2**64) < 1
    return len(visited) // 4


if __name__ == "__main__":
    print(check_mixed(), "affine-graph tests;", check_spread(), "private kernel tests;",
          check_orbits(), "order-four orbits;", check_explicit(), "quadric hyperplanes;",
          check_delayed(), "rotating obstruction windows")
