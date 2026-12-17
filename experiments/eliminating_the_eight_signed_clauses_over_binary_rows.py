"""The binary degree price of replacing the actual masked gates by affine forms.

Run closure through all available multiplications after the three masked
input definitions are substituted. A local unmasked clause may have
several different instances in a single print.
"""

from itertools import combinations, product

from choosing_one_masked_site_on_the_genuine_power_address import reprint
from comparing_all_graded_rows_of_the_old_measurement_test import (
    Cube,
    equal,
    inside,
    ones,
)


def templates():
    # Binary forms use bit 0 as the constant.
    held = [c for c in product((1, -1), (2, -2), (3, -3)) if c != (-1, -2, -3)]
    for c in held:
        yield "pins", held, c, int(c[0] > 0 or c[1] > 0)
    for sign in (1, -1):
        old = [(-1, 2 * sign, j) for j in (3, -3)]
        for c in old:
            yield "clamp", old, c, 1
    old = [(2, 1, 3), (-1, -2, 3), (-1, -2, -3)]
    yield "dummy", old, old[0], 6
    old = [(-1, -2, 3), (-1, -2, -3)]
    for c in old:
        yield "negative", old, c, 1
    old = [(-1, -2, 3)] + [(-3, x, j) for x in (1, 2) for j in (4, -4)]
    yield "collision", old, old[0], 9
    old = [(1, 2, 3)] + [
        (-x, -y, j) for x, y in combinations((1, 2, 3), 2) for j in (4, -4)
    ]
    yield "positive", old, old[0], 9


def row(C, clause):
    # Reprint on four names. Variable five is the pad r, variable six the output.
    def lit(x):
        if x == 1:
            return 32
        if x == 8:
            return 64
        assert 4 <= x <= 7
        return (1 << (x - 3)) ^ 32

    v = 1
    for t in clause:
        a = lit(abs(t)) ^ (t > 0)
        u = v * (a & 1)
        for j in ones(a >> 1):
            u ^= C.mul(v, j)
        v = u
    return v


def local():
    C = Cube(6, 3)
    signatures = {}
    count = 0
    for name, F, c, y in templates():
        _, clauses = reprint(4, [c], (0, 0, 0))
        R = [row(C, r) for r in clauses[:8]]
        old = [C.clause(f) for f in F]
        actual = C.close(old + R)
        alias = C.close(old + [y ^ 32 ^ 64])
        assert not inside(1, actual) and not inside(1, alias)
        assert inside(y ^ 32 ^ 64, actual)
        assert all(inside(v, alias) for v in R)
        assert equal(actual, alias)
        assert inside(C.clause(c), C.close(R))
        signatures.setdefault(name, set()).add(len(actual))
        count += 1
    print("local", count, [(k, sorted(v)) for k, v in signatures.items()])

    # With arbitrary old data, an OR output need not be affine even
    # after adding the defining triple.
    _, clauses = reprint(4, [(1, 2, 3)], (0, 0, 0))
    R = [row(C, r) for r in clauses[:8]]
    rows = C.close(R)
    assert all(not inside(64 ^ lin, rows) for lin in range(64))
    print("bare clause no affine alias", len(rows))


def synchronized():
    # Many different E_P. Every copy has the same projected B and the
    # same q. All 32 selected terms are checked as binary forms.
    from random import Random

    import paying_for_one_direction_of_a_planted_clause_test as paid

    rng = Random(1876)
    checked = 0
    for q in range(2 << paid.N):
        B = [rng.getrandbits(paid.N + 1) for _ in range(paid.T)]
        prefix = 0
        for i in range(paid.N):
            for state in (2 * paid.N + 12 + i, 2 * paid.N + 13 + i):
                for bit in (0, 1 << i):
                    d = (1 << state) | bit
                    v = prefix ^ (2 * bit)
                    P = q ^ v
                    forms, _, _, _, _ = paid.extend(P)
                    raw = paid.aligned(forms, B, rng)
                    folded = paid.folded(raw)
                    assert [paid.apply(forms, row) for row in folded] == B
                    assert paid.apply(forms, 2 * d) == q
                    checked += 1
                if state == 2 * paid.N + 12 + i:
                    prefix ^= 2 << i
    print("linked binary observations", checked)


if __name__ == "__main__":
    local()
    synchronized()
