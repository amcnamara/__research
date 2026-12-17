"""Exact binary degree comparison on the existing mixed-product address controls.

The measured chart also includes ancillary linear pins. We compare
deductions both before and after adding those pins to the old equations.
"""

from comparing_all_graded_rows_of_the_old_measurement_test import Cube, inside, ones
from pricing_a_genuine_address_by_public_quadratic_derivatives import (
    budget,
    concealed,
    forced,
)


def as_row(C, f):
    v = C.linear(f.lin, f.const)
    for i, m in enumerate(f.rows):
        for j in ones(m):
            v ^= C.mul(1 << (i + 1), j)
    return v


def fixed_print(fs, lin, word):
    from random import Random

    from pricing_a_genuine_address_by_public_quadratic_derivatives import (
        address,
        extend,
        linear,
        program,
    )

    ops, pins = program(fs, lin)
    n = fs[0].n
    N = n + len(ops)
    assert N == 457 and word == 1009
    full = extend(word, n, ops)
    assert all((full >> i) & 1 == b for i, b in pins)
    rng = Random(137)
    groups = [[rng.getrandbits(N + 1) for _ in range(5)] for _ in range(5)]
    assert address(full, [linear(g, 31) for g in groups]) == 7
    print("matched old names, pins, address", N, len(pins), 7)


def check(m, s, r):
    fs, shift, word, lin = concealed(m, s, r, 1881 + 10 * m + r)
    n = fs[0].n
    item = budget(fs)
    assert item[0] == shift and len(item[3]) == 2 * m * r - r * r
    tests = forced(fs, item) if r == s else [(0, 1)]
    for d in range(2, s + 3):
        C = Cube(n, d)
        initial = [as_row(C, f) for f in fs]
        rows = C.close(initial)
        done = all(inside(C.linear(x, y), rows) for x, y in tests)
        if r == s:
            assert not inside(1, rows)
            pinned = C.close(initial + [C.linear(x, y) for x, y in lin])
            assert not inside(1, pinned)
            recovered = sum(
                inside(C.linear(1 << i, word >> i & 1), pinned) for i in range(n)
            )
        else:
            recovered = None
        print(
            (m, s, r),
            "degree",
            d,
            "rank",
            len(rows),
            "linear",
            sum(i <= n for i in rows),
            "includes",
            done,
            "pinned bits",
            recovered,
        )
        assert done == (d == s + 2)
        if r == s:
            assert recovered == n
    if (m, s, r) == (3, 2, 2):
        fixed_print(fs, lin, word)


if __name__ == "__main__":
    for s in (1, 2):
        for r in (s, s + 1):
            check(s + 1, s, r)
