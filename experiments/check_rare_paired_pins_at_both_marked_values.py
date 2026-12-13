"""A growing pin with the same five distinct joint outputs at both marked values."""

from itertools import combinations
from math import comb

from check_one_batch_for_distinct_pinned_syndromes import (
    ROWS, SHIFT, SUPPORT, address, lifts, syndrome, valid,
)


def check(a):
    n = 24 * a
    t = 3 * (a + 1)
    rows = tuple(sum(1 << ((i + k) % n) for k in range(3)) for i in range(n))
    matrix = ROWS + tuple(r << 24 for r in rows)
    assert len(matrix) == 8 * t and all(r.bit_count() == 3 for r in matrix)
    assert all(syndrome(1 << i, matrix).bit_count() == 3 for i in range(8 * t))
    # The three nonzero homogeneous solutions. The first two bits determine the rest.
    directions = []
    for start in range(4):
        x = start
        for i in range(2, n):
            x |= (((x >> (i - 1)) ^ (x >> (i - 2))) & 1) << i
        assert syndrome(x, rows) == 0
        directions.append(x)
    assert {x.bit_count() for x in directions[1:]} == {16 * a}
    assert 16 * a > 2 * t
    u = (1 << (3 * a)) - 1
    effect = syndrome(u, rows)
    count = comb(n - 2, 3 * a - 1)
    for sign in (0, 1):
        shift = ((1 << (3 * a)) | 1) if sign else 0
        literal = (shift << 24) | 1
        sigma = syndrome(literal, matrix)
        assert literal.bit_count() <= t and (literal >> 24) & 1 == sign
        assert sigma == (syndrome(shift, rows) << 24) | SHIFT
        for x in (u, u ^ shift):
            assert [x ^ h for h in directions if (x ^ h).bit_count() <= t] == [x]
            assert x.bit_count() == t - 3
        sizes = {}
        for y in range(16):
            for w in range(16):
                if not valid(y, w):
                    continue
                x, z = lifts(y, w)
                first = x | (u << 24)
                second = z | ((u ^ shift) << 24)
                target = address(y) | (effect << 24)
                assert max(first.bit_count(), second.bit_count()) <= t
                assert syndrome(first, matrix) == target
                assert syndrome(second, matrix) == target ^ sigma
                assert ((first ^ second) >> 24) & 1 == sign
                sizes[y] = sizes.get(y, 0) + 1
        assert sizes == dict(zip(SUPPORT, (1, 2, 1, 1, 2)))
        if a == 1:
            # One independent base address. All 508 can be combined by direct sum.
            seen = set()
            for indices in combinations([j for j in range(1, n) if j != 3 * a], 3*a - 1):
                x = 1 + sum(1 << j for j in indices)
                z = x ^ shift
                assert x.bit_count() == z.bit_count() == 3 * a
                assert syndrome(z, rows) ^ syndrome(x, rows) == sigma >> 24
                seen.add(syndrome(x, rows))
            assert len(seen) == count
    print("N", len(matrix), "marked distance", 16*a, "cap", t,
          "both signs, at least", 508 * count, "unpinned, five pinned")


if __name__ == "__main__":
    for size in (1, 2, 5, 10):
        check(size)
