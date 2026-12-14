"""Exact block distributions, nonvanishing weights, and union-bound thresholds."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import ceil, floor

import numpy as np
from coupled_demand_multipliers_with_correct_prime_laws import Arm, quotient
from independent_block_reads_of_coupled_demand_multipliers import Masked, values
from linear_support_by_two_recovered_evaluation_spaces import Layer, units
from spurious_covers_from_certified_upper_multipliers import growth


def forbidden_zero_control():
    # Source at zero. Complete the fixed constant 1 with two free coefficients.
    L = Layer(3, 5, units(2), 3)
    sy = tuple(L.vector(i) for i in range(9))
    inv = {z: quotient(L, sy[1], z) for z in sy[1:]}
    out = [values(L, (sy[1], a, b))[1:] for a, b in product(sy, repeat=2)]
    assert sum(sy[0] in v for v in out) == 30
    for k in (1, 2, 3):
        for idx in combinations(range(4), k):
            counts = Counter()
            rej = Counter()
            for vals in out:
                t = [vals[i] for i in idx]
                possible = [sy[1:] if u == sy[0] else (inv[u],) for u in t]
                for a in product(*possible):
                    counts[a] += 8 ** (k - t.count(sy[0]))
                    if sy[0] not in vals:
                        rej[a] += 1
            if k <= 2:
                assert set(counts.values()) == {81} and len(counts) == 8**k
                if k == 1:
                    assert set(rej.values()) == {6, 7}
                else:
                    assert len(rej) == 51 and set(rej.values()) == {1}
            else:
                assert len(counts) == 332
    print("reject", 30, "of", len(out), "rescued singles/pairs all 81")


def nonvanishing():
    # Prescribed constant at zero. For points 1..5 the five scaled
    # evaluations must sum to that constant (Lagrange interpolation).
    L = Layer(3, 6, units(2), 5)
    nz = tuple(product(range(3), repeat=2))[1:]
    pairs = tuple(combinations_with_replacement(nz, 2))
    # Inverse Gram coefficients for unordered-pair counts. Each
    # position is exchangeable. Verification only needs the following
    # integers and the field calculation, no solver or symmetry reduction.
    coefficients = (
        1904,
        2044,
        1939,
        1904,
        2304,
        1904,
        1904,
        1904,
        1904,
        1939,
        2304,
        1904,
        1904,
        1904,
        1904,
        1974,
        1939,
        1939,
        2079,
        1939,
        1939,
        1904,
        1904,
        1904,
        1904,
        2044,
        1904,
        1904,
        2044,
        1904,
        2304,
        1904,
        1904,
        1904,
        2304,
        1904,
    )
    c = dict(zip(pairs, coefficients, strict=True))

    def sub(a, b):
        return tuple((x - y) % 3 for x, y in zip(a, b, strict=True))

    def weight(i):
        x = L.vector(i)
        v = L.vector(1)
        for j in range(1, 6):
            if j != i:
                z = L.vector(j)
                v = L.mul(v, quotient(L, sub(L.vector(0), z), sub(x, z)))
        return v

    scale = list(map(weight, range(1, 6)))
    tables = {s: Counter() for k in range(1, 4) for s in combinations(range(5), k)}
    plain = Counter()
    rows = Counter()
    for coeff in product((L.vector(1),), *(tuple(L.vector(i) for i in range(9)) for _ in range(4))):
        vals = values(L, coeff)[1:]
        if L.vector(0) in vals:
            continue
        w = [L.mul(a, b) for a, b in zip(scale, vals, strict=True)]
        assert tuple(sum(v) % 3 for v in zip(*w, strict=True)) == L.vector(1)
        raw = sum(c[k] for k in combinations(sorted(w), 2))
        h, r = divmod(raw, 60)
        assert h > 0 and r == 0
        rows[h] += 1
        plain[vals[:2]] += 1
        for s, table in tables.items():
            table[tuple(vals[i] for i in s)] += h

    assert (sum(rows.values()), min(rows), max(rows)) == (3641, 322, 384)
    assert set(plain.values()) == {56, 57}
    for s, table in tables.items():
        assert sum(table.values()) == 1197504 and len(table) == 8 ** len(s)
        if len(s) <= 2:
            assert set(table.values()) == {1197504 // 8 ** len(s)}
        else:
            assert (min(table.values()), max(table.values())) == (2280, 2664)
    print(
        "nonvanishing",
        sum(rows.values()),
        "weights",
        min(rows),
        max(rows),
        "all pair cells",
        1197504 // 64,
    )


def coupled():
    def arm(q):
        return Arm(Layer(q, 3, units(7)[:2], 2), (0, 0, 1, 1, 1, 1, 1), (1, 1))

    law = Masked(1, arm(3), arm(5), 2)
    R = law.radix
    assert R == 192
    w = {(x, y): z for x, y, z in law.table}

    def polys(t, first):
        # Conditional on first multiplier first. A zero intercept
        # reaches it via a rescue, one nonzero intercept reaches it directly.
        L = t.upper
        nz = L.q**L.size - 1
        for wt, f in [(1, L.vector(0)), (nz, quotient(L, t.z, first))]:
            for j in range(nz + 1):
                yield wt, values(L, (f, L.vector(j)))[1:]

    a, b = law.arms
    pairs = [law.pair(i, False) for i in range(R)]
    where = {p: i for i, p in enumerate(pairs)}

    def vector(v, h):
        if not any(v) or not any(h):
            return [1] * R
        return [w.get((a.upper.mul(v, px), b.upper.mul(h, py)), 0) for px, py in pairs]

    v0, u0 = pairs[0]
    maps = {
        (a.upper.vector(i), b.upper.vector(j)): vector(a.upper.vector(i), b.upper.vector(j))
        for i in range(9)
        for j in range(25)
    }
    ls = []
    rs = []
    for (s1, f), (s2, g) in product(polys(a, v0), polys(b, u0)):
        ls.append([t * s1 * s2 for t in maps[f[0], g[0]]])
        rs.append(maps[f[1], g[1]])
    H = np.array(ls, dtype=np.int64).T @ np.array(rs, dtype=np.int64)
    baseline = 225**2
    assert int(H.sum()) == baseline * R**2
    assert (H.min(), H.max(), H[0, 0]) == (11073, 202561, 27265)
    # Divide either whole list by its first symbol. The law is invariant
    # by independent global scalings of both free polynomials and rescues.
    for j, n in enumerate((8, 24)):
        for ax in (j, j + 2):
            assert np.all(H.reshape(8, 24, 8, 24).sum(axis=ax) == n * baseline)
        result = np.zeros_like(H)
        for i in range(n):
            p = [t.upper.vector(1) for t in law.arms]
            p[j] = law.arms[j].upper.vector(i + 1)
            ix = [where[a.upper.mul(x, p[0]), b.upper.mul(y, p[1])] for x, y in pairs]
            result += H[np.ix_(ix, ix)]
        assert np.all(result == n * baseline)
    tv = F(int(abs(H - baseline).sum()), 2 * int(H.sum()))
    assert tv == F(2124781, 14580000)
    # Interfere addresses 0 and 1 after a single pair lookup. Keep
    # +/- scores on the required target, sending all other outcomes to
    # the fair coin. Only score if the second lookup hits at address 2.
    for x, y, z in product(range(2), repeat=3):
        plus = F((x + y) ** 2, 4)
        minus = F((x - y) ** 2, 4)
        rest = 1 - plus - minus
        assert rest >= 0 and plus + minus + rest == 1
        assert z * (plus - minus) == x * y * z
    gap = F(baseline - int(H[0, 0]), 2 * baseline * R**3)
    print("conditional table", H.shape, H.min(), H.max(), "TV", tv, "two-query gap", gap)


def log_bounds(x):
    # Positive rational log by the atanh series and a geometric tail.
    y = (F(x) - 1) / (F(x) + 1)
    n = 48
    lo = 2 * sum(y ** (2 * i + 1) / (2 * i + 1) for i in range(n))
    return lo, lo + 2 * y ** (2 * n + 1) / ((2 * n + 1) * (1 - y * y))


def cutoff():
    x = growth(4)
    assert (x.d, x.D, x.full) == (88, 22528, 176)
    assert 10001**2000 < 2 * 10000**2000
    cases = (
        (101, 101, 98, F(15, 14), 9437, 414),
        (101, 23, 9, F(3, 2), 9735, 458),
        (23, 101, 19, F(5, 4), 10496, 458),
    )
    for a, b, digits, surv, target, suff in cases:

        def bound(i, loss, a=a, b=b, digits=digits, surv=surv):
            return (a * log_bounds(3)[i] + b * log_bounds(5)[i] + loss * log_bounds(2)[i]) / (
                100 * digits * log_bounds(surv)[1 - i]
            )

        lo, hi = bound(0, 14), bound(1, 14)
        assert floor(lo * x.D) + 1 == target == floor(hi * x.D) + 1
        sharp = bound(1, F(3601, 400))
        assert sharp < F(suff, 1000)
        assert ceil(F(suff * x.D, 1000)) < F(127 * x.D, 256) - F(x.D, 100)
        print(
            "inherited interval in billionths",
            floor(lo * 10**9),
            ceil(hi * 10**9),
            "blocks",
            target,
            "refined sufficient",
            ceil(F(suff * x.D, 1000)),
        )


if __name__ == "__main__":
    forbidden_zero_control()
    nonvanishing()
    coupled()
    cutoff()
