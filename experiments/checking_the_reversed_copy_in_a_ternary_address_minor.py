"""Signed Gram identity on unequal selections for the r1880 row test.

All complex entries are small Gaussian dyadics. The test uses exact equality.
The earlier diagonal tests alone cannot detect dropping the reversal in a
correlation between different selections.
"""

from itertools import combinations, product
from math import prod

from a_principal_minor_on_the_old_measurement import (
    block, border, coupled, pf, restrict, star,
)


def tr(a):
    return [list(u) for u in zip(*a, strict=True)]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in tr(b)] for row in a]


def congruence(q, a):
    if not a[0]:
        return []
    return mm(tr(a), mm(q, a))


def orthogonal(signs):
    return [[v * (-1)**((i & j).bit_count()) / 2
             for j in range(4)] for i, v in enumerate(signs)]


def four():
    # A rank-two partial isometry Q with non-real congruence bases.
    u = orthogonal([1, 1j, 1j, -1])
    j = [[0, 1], [-1, 0]]
    v = [row[2:] for row in u]
    p = [row[:2] for row in u]
    q = mm(mm(p, j), tr(p))
    z = coupled(v, star(v), (1, 1))
    d = block(q, star(q, -1), z)
    assert mm(d, tr(star(d))) == [[int(i == j) for i in range(8)] for j in range(8)]
    return q, v


def columns():
    i4 = [[int(i == j) for i in range(4)] for j in range(4)]
    for u in i4, orthogonal([-1j, 1, 1j, 1]):
        for size in range(5):
            for s in combinations(range(4), size):
                yield [[r[j] for j in s] for r in u]


def gram_test():
    q, v = four()
    records = []
    for a in columns():
        t = congruence(q, a)
        w = mm(tr(a), v)
        factors = [border(t, w, s) for j in range(3)
                   for s in combinations(range(2), j)]
        assert sum((f*f.conjugate()).real for f in factors) <= 1
        records.append((t, w, factors))
    seen = bad = unequal = 0
    for (t, w, f), (other, h, g) in product(records, repeat=2):
        expected = sum(x*y.conjugate() for x, y in zip(f, g, strict=True))
        b = block(t, star(other, -1), coupled(w, star(h), (1, 1)))
        raw = pf(b)
        both = list(range(len(t))) + list(range(len(t), len(b)))[::-1]
        assert pf(restrict(b, both)) == expected
        bad += raw != expected
        unequal += raw != expected and len(t) != len(other)
        seen += 1
    # The supervisor's empty versus full check.
    j = [[0, 1], [-1, 0]]
    assert pf(star(j, -1)) == -1 and pf(j) == 1
    assert unequal
    return seen, bad, unequal


def applied(row, a, b):
    return sum(((mask & a).bit_count() & (b >> i) & 1) << i
               for i, mask in enumerate(row))


def walk(schedule, word):
    a = word[0]
    for row, b in zip(schedule, word[1:], strict=True):
        a = applied(row, a, b)
    return a


def parity_cube():
    # Tiny filters use odd masks obtainable by adding seven coordinates.
    # Check the complete corner identity and count the exceptional cubes.
    n = 3
    schedule = [(7, 1, 4), (1, 2, 7)]
    words = list(product(range(2**n), repeat=len(schedule)+1))
    table = {a: walk(schedule, a) for a in words}
    zeros = sum(x == 0 for x in table.values())
    seen = bad = 0
    for a, b in product(words, repeat=2):
        folded = 0
        for x in product(*zip(a, b, strict=True)):
            folded ^= table[x]
        assert folded == table[tuple(i ^ j for i, j in zip(a, b, strict=True))]
        bad += folded == 0
        seen += 1
    assert bad == zeros * len(words)
    return seen, bad


def half_rule():
    a = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]
    for x, y in product((0, 1), repeat=2):
        assert pf(restrict(a, [i for i in range(4) if (x, y)[i % 2]])) == (-1)**(x*y)
    # The crossing computes a product sign without ever selecting by
    # both inputs. Check the parity convention at the middle state.
    schedule = [(1, 7, 4), (7, 2, 1), (2, 4, 7)]
    for x in product(range(8), repeat=4):
        mid = walk(schedule[:1], x[:2])
        factors = []
        for j in range(3):
            left = (mid >> j) & 1
            right = walk(schedule[1:], (1 << j, *x[2:])).bit_count() & 1
            factors.append(pf(restrict(a, [i for i in range(4)
                                           if (left, right)[i % 2]])))
        assert prod(factors) == (-1)**walk(schedule, x).bit_count()
    return 8**4


if __name__ == "__main__":
    print("Selections, omitted reversals, unequal sizes", *gram_test())
    print("Cubes and vanishing differences", *parity_cube())
    print("Half-row crossings", half_rule())
