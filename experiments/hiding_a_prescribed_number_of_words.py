"""A prescribed number of graph points after the predicate list is public."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial, prod

from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    public_rows,
    verify,
)
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity


def rows(off):
    """Three tag bits u0,u1,y. Register 4 is the other possible low bit.

    Each clause fixes one register value at one input pair. The second
    copy is flipped only in a disabled source. No padding is simplified.
    """
    tables = [
        (1, 3, 0b0110),  # u0 xor y
        (1, 2, 0b1000),  # truncation, visible order
        (4, 2, 0b1000),  # truncation, sheared order
        (1, 3, 0b0110),  # y xor first low bit
        (4, 3, 0b0110),  # y xor other low bit
        (2, 3, 0b0110),  # y xor high bit
    ]
    out = []
    for w, (a, b, mask) in enumerate(tables, 4):
        for k in range(4):
            v = mask >> k & 1
            lit = w if v else -w
            miss = (-a if k & 1 else a, -b if k & 2 else b)
            out.extend([(*miss, lit), (*miss, -lit if (w, v) in off else lit)])
    return out


@cache
def solve(off):
    clauses = rows(off)
    return frozenset(
        t
        for t in range(512)
        if all(any((t >> (abs(i) - 1) & 1) == (i > 0) for i in c) for c in clauses)
    )


def physical():
    initial = solve(())
    assert len(initial) == 8 and len({a % 8 for a in initial}) == 8
    tests = changes = steps = 0
    seen = set()
    for g, m, bit, add in product(range(2), (3, 4), range(2), range(2)):
        region = set()
        for t in initial:
            y = t >> 2 & 1
            x = (t & 3) ^ (g * y)
            if x < m and y == ((x >> bit & 1) ^ add):
                region.add(t)
        assert len(region) == m
        off = [(7 + g if bit == 0 else 9, 1 - add)]
        if m == 3:
            off.append((5 + g, 1))
        last = None
        for n in range(len(off) + 1):
            actual = solve(tuple(off[:n]))
            assert region <= actual
            steps += 1
            # A circuit observer may inspect every repeated literal.
            r = rows(off[:n])
            assert len(r) == 48
            mism = sum(r[i] != r[i + 1] for i in range(0, len(r), 2))
            score = len([t for t in region if ((t >> 1) ^ mism) & 1])
            changes += last is not None and last != score
            last = score
        assert actual == region
        seen.add(actual)
        if (m, bit, add) != (3, 0, 1):
            continue
        body = HashBody(9, rows(off))
        for polarity in (0, 1):
            mask = 2 * (1 << 2)
            h = body.history(0, 0, [0] * (body.q - 1), mask, polarity)
            arms = public_rows(body, None, h)
            for t, b in product(sorted(initial), range(2)):
                ok = verify(body, h, b, arms[b], body.complete(h, b, [t]))
                assert ok == (t in region and b == polarity ^ parity(t & (mask >> 1)))
                tests += 1
        print("signed", g, body.n, len(body.base), sorted(region))
    assert tests == 64
    print("hybrids, regions, changes, signed checks", steps, len(seen), changes, tests)


def column(m, x, y):
    # T selects u=0. The r hit events require r distinct second coordinates.
    moments = [
        F(comb(m, r) * prod(y - i for i in range(r)), (x * y) ** r)
        for r in range(m + 1)
    ]
    single = sum((-1) ** (r - 1) * r * moments[r] for r in range(1, m + 1))
    force = 2 * sum((F(-1, 2) ** r - (-1) ** r) * moments[r] for r in range(m + 1))
    return single, force


def distribution(q):
    out = [1]
    for n in q:
        out = [(4 - n) * a + n * b for a, b in zip(out + [0], [0] + out, strict=True)]
    return out


def census():
    # Quotient by independent translations in each of four columns,
    # and arbitrary column permutations. These preserve the random law.
    orbits = {}
    for s in range(16):
        orbits[s] = min(
            sum((s >> j & 1) << (j ^ a) for j in range(4)) for a in range(4)
        )
    classes = Counter(
        tuple(sorted(map(orbits.get, t))) for t in product(range(16), repeat=4)
    )
    assert len(classes) == 210 and sum(classes.values()) == 65536
    for m in (3, 4):
        den = 256 * 4**m
        best = [(0, 0), (0, 0), (0, 0)]
        for t in classes:
            n = sum(s.bit_count() for s in t)
            mass = [0] * (m + 1)
            for a in product(range(4), repeat=4):
                q = [sum(t[j] >> (i ^ a[j]) & 1 for j in range(4)) for i in range(m)]
                for j, w in enumerate(distribution(q)):
                    mass[j] += w
            assert sum(mass) == den
            binomial = [
                F(comb(m, j) * n**j * (16 - n) ** (m - j), 16**m) for j in range(m + 1)
            ]
            actual = [F(v, den) for v in mass]
            z = F(m * n, 16)
            assert sum(j * v for j, v in enumerate(actual)) == z
            fees = (
                actual[1],
                sum(F(1, 2 ** (j - 1)) * actual[j] for j in range(1, m + 1)),
            )
            if t == (1, 1, 1, 1):
                assert fees == column(m, 4, 4)
            tv = sum(abs(v - u) for u, v in zip(binomial, actual, strict=True)) / 2
            for i, v in enumerate((*fees, tv)):
                best[i] = max(best[i], (v, n))
        print(
            "all 65536 sets", m, len(classes), "max single, force, TV with sizes", best
        )
    for y in (4, 16, 64, 256, 4096):
        single, force = column(4, 4, y)
        print("column", y, "fixed 1 1, hidden", float(single), float(force))
    assert 0 < single - F(27, 64) < F(1, 8000)
    assert 0 < force - 2 * (F(7, 8) ** 4 - F(3, 4) ** 4) < F(1, 8000)


def tails():
    # Check the bounded Newton interpolation remainder against each
    # possible assignment of the indicator values by summing absolute
    # coefficients, including the point mass of the true payoff.
    checks = 0
    for n in range(1, 51):
        for k in range(1, n + 1):
            coeff = [
                sum((-1) ** (r - j) * comb(r, j) * comb(n, r) for r in range(j, k))
                for j in range(k)
            ]
            assert 1 + sum(map(abs, coeff)) <= 3**k * comb(n, k)
            assert comb(n, k) * factorial(k) <= n**k
            checks += 1
    print("truncated interpolation", checks)


if __name__ == "__main__":
    physical()
    census()
    tails()
