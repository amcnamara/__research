"""Integral zero-sum certificates for the same signed SAT block tests.

Index lists are finite-dimensional abelian groups. Roots of unity are
stored by exponent modulo six. In the Fano packets no four disjoint
nonempty zero sums are possible, even though all cubic tests are covered.
"""

from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import comb
from operator import xor
from random import Random

from meeting_a_modular_condition_and_a_polynomial_test_at_once import (
    B,
    V,
    block,
    index,
    pairs,
    vertex,
)
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions
from two_independent_permission_sets_for_a_shared_linear_sketch import members


def direct_certificate(coeff, moduli, phases, degree):
    n = len(coeff)
    assert len(phases) == n
    characters = list(product(*(range(m) for m in moduli)))

    def angle(a, v):
        return sum((6 // m) * x * y for m, x, y in zip(moduli, a, v, strict=True)) % 6

    matches = [
        sum(angle(a, v) == p for v, p in zip(coeff, phases, strict=True))
        for a in characters
    ]
    assert min(matches) > degree
    # Powers of exp(-2 pi i/6) in its integral power basis.
    root = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    zero = []
    values = []
    for s in range(1 << n):
        if any(sum(coeff[i][j] for i in members(s)) % m for j, m in enumerate(moduli)):
            continue
        zero.append(s)
        exp = (3 * s.bit_count() + sum(phases[i] for i in members(s))) % 6
        values.append(root[exp])
    assert values[0] == (1, 0)
    for t in range(1 << n):
        if t.bit_count() <= degree:
            for r in (0, 1):
                assert (
                    sum(c[r] for s, c in zip(zero, values, strict=True) if s & t == t)
                    == 0
                )
    print(
        "length matches weights", n, min(matches), dict(sorted(Counter(values).items()))
    )
    return zero, values


def packet():
    C = [tuple(u >> j & 1 for j in range(3)) + (0,) for u in range(1, 8)]
    C += [(0, 0, 0, 1)] * 3
    zero, values = direct_certificate(C, [2, 2, 2, 3], [0] * 8 + [2, 4], 3)
    assert len(zero) == 32
    assert all(c == 0 for b, c in values)

    @lru_cache(None)
    def pack(s):
        return max((1 + pack(s ^ t) for t in zero[1:] if t & s == t), default=0)

    assert pack(1023) == 3
    # Endpoint interpolation on weights 0,3,4,7 in the Fano code.
    for s in zero:
        w = (s & 127).bit_count()
        assert w in (0, 3, 4, 7)
        a = s >> 7 & 1
        assert -(w - 3) * (w - 4) * (w - 7) * (1 - a) == 84 * (s == 0)
        assert w * (w - 3) * (w - 4) * a == 84 * (s == 1023)
    print("disjoint maximum", pack(1023), "vs degree", 3)
    return zero


def extension():
    # Here the second coordinate in the cyclotomic basis really occurs.
    C = [c for c in ((1, 0), (0, 1), (1, 1), (1, 2)) for _ in range(3)]
    _, values = direct_certificate(C, [3, 3], [0, 2, 4] * 4, 3)
    assert any(b for a, b in values)


def assignment():
    # Arbitrarily repeated columns are allowed. Use exact integer
    # potentials 2^(length - number of matches) to choose the roots.
    rng = Random(16122026)
    h = 6
    r = 4
    n = 680
    d = 64
    characters = list(product(range(h), repeat=r))
    assert h**r * sum(comb(n, i) * (h - 1) ** (n - i) for i in range(d + 1)) < h**n
    hits = [0] * len(characters)
    columns = []
    roots = []
    for _ in range(n):
        v = rng.choice(characters)
        columns.append(v)
        colors = [sum(a * b for a, b in zip(c, v, strict=True)) % h for c in characters]
        mass = [0] * h
        for value, j in zip(colors, hits, strict=True):
            mass[value] += 1 << (n - j)
        best = max(range(h), key=mass.__getitem__)
        roots.append(best)
        hits = [j + int(value == best) for value, j in zip(colors, hits, strict=True)]
    for c, j in zip(characters, hits, strict=True):
        assert j == sum(
            sum(a * b for a, b in zip(c, v, strict=True)) % h == p
            for v, p in zip(columns, roots, strict=True)
        )
    assert min(hits) > d
    assert n < (d + 1) * (1 + r * (h - 1))
    print(
        "large check",
        len(characters),
        n,
        d,
        min(hits),
        max(hits),
        "earlier packet cost at least",
        (d + 1) * (1 + r * (h - 1)),
    )


def sharp_lists(zero):
    repeats = 3
    n = 10 * repeats
    length = 8 * comb(V, 3)
    # Exactly the earlier catalogue and static constraints, different
    # nonconstant positions. All unmentioned permissions are one.
    base = {
        index(*(vertex(b, i, a) for a in range(3)))
        for b, i in product(range(B), range(4))
    }
    lists = [block(b) for b in range(n)]
    pos = [E[0][0] for E in lists]
    full = base.union(*(g for E in lists for g in E))
    labels = base.union(
        *(g for E in lists for (i, j), g in zip(pairs, E, strict=True) if i == 0)
    )
    assert base < labels < full and max(full) < length
    A = Permissions(V)
    A.check(base, True)
    A.check(labels, True)
    A.check(full, False)
    for E in lists:
        A.check(base.union(*E), False)

    def group(s):
        for i in range(repeats):
            u = s >> (10 * i) & 1023
            if (
                reduce(xor, (j + 1 for j in members(u & 127)), 0)
                or (u >> 7).bit_count() % 3
            ):
                return False
        return True

    assert [u for u in range(1024) if group(u)] == zero

    def poly(s):
        left = right = 1
        for i in range(repeats):
            u = s >> (10 * i) & 1023
            w = (u & 127).bit_count()
            a = u >> 7 & 1
            left *= -(w - 3) * (w - 4) * (w - 7) * (1 - a)
            right *= w * (w - 3) * (w - 4) * a
        return left - right

    def read(s):
        return sum(1 << i for i, k in enumerate(pos) if k in s)

    assert read(base) == 0 and read(full) == read(labels) == (1 << n) - 1
    passed = []
    for words in product(zero, repeat=repeats):
        s = sum(u << (10 * i) for i, u in enumerate(words))
        assert group(s)
        if poly(s) % 5:
            passed.append(s)
    assert passed == [0, (1 << n) - 1]
    print(
        "signed length, degree, both masks",
        length,
        4 * repeats - 1,
        passed,
        "of",
        len(zero) ** repeats,
        "in",
        1 << n,
    )


if __name__ == "__main__":
    Z = packet()
    extension()
    assignment()
    sharp_lists(Z)
