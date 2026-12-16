"""Two controls for a generalized modular condition on the graph programme.

The old colour law admits an almost-sure monotone branch with no negative.
Use exact integers for its changed mass after independent edge deletions.
The second test has a proper quotient that is visible at just one block.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, log2

from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions

T = 90
V = 3 * T
minimum = T // 4 + 1


def law(t):
    """Every thinning passing the triple rows can only merge old classes."""
    before = after = 0
    upper = t * t // 3
    for a in range(t + 1):
        for b in range(t - a + 1):
            c = t - a - b
            multiplicity = comb(t, a) * comb(t - a, b)
            x = [u for u in (a, b, c) if u]
            if min(x) > t // 4:
                before += multiplicity
            d = a * b + b * c + a * c
            assert d <= upper
            # Coarsenings of the list of nonempty colour classes.
            trials = [x]
            if len(x) >= 2:
                trials.append([t])
            if len(x) == 3:
                trials.extend([u, t - u] for u in x)
            for y in trials:
                if min(y) > t // 4:
                    e = sum(u * v for u, v in combinations(y, 2))
                    after += multiplicity * 2**e * 3 ** (upper - d)
    return Fraction(before, 3**t), Fraction(after, 3 ** (t + upper))


def graphs():
    # Check the exact formula against all labels and every thinning.
    t = 5
    E = list(combinations(range(t), 2))
    valid = {}
    for i in range(1 << len(E)):
        edges = {e for j, e in enumerate(E) if i >> j & 1}
        H = all(
            sum(e in edges for e in combinations(I, 2)) % 4 != 1
            for I in combinations(range(t), 3)
        )
        M = all(sum(x in e for e in edges) < t - t // 4 for x in range(t))
        valid[i] = int(H and M)
    before = after = 0
    for f in product(range(3), repeat=t):
        x = sum(1 << j for j, (a, b) in enumerate(E) if f[a] != f[b])
        before += valid[x]
        y = x
        while True:
            after += valid[y] * (2 ** y.bit_count()) * 3 ** (len(E) - x.bit_count())
            if y == 0:
                break
            y = (y - 1) & x
    assert law(t) == (Fraction(before, 3**t), Fraction(after, 3 ** (t + len(E))))
    p, z = law(T)
    assert p > Fraction(4, 5) and z < Fraction(1, 2**141)
    print("old and thinned probability, base-two logarithms", log2(p), log2(z))


def literal():
    def vertex(i, k):
        return i * 3 + k + 1

    def index(*c):
        i = permission_index(V, c)
        assert decode_corner(V, i) == tuple(sorted(c, key=abs))
        return i

    base = {index(*(vertex(i, k) for k in range(3))) for i in range(T)}
    groups = {
        (i, j): [
            index(-vertex(i, k), -vertex(j, k), s * vertex(i, (k + 1) % 3))
            for k, s in product(range(3), (-1, 1))
        ]
        for i, j in combinations(range(T), 2)
    }
    assert len(base.union(*groups.values())) == T + 6 * comb(T, 2)
    P = Permissions(V)

    def judge(E, H, M, sat):
        row = base.union(*(groups[e] for e in E))
        z = {e for e, v in groups.items() if v[0] in row}
        assert z == E
        assert (
            all(
                sum(e in z for e in combinations(U, 2)) % 4 != 1
                for U in combinations(range(T), 3)
            )
            == H
        )
        assert all(sum(i in e for e in z) <= T - minimum for i in range(T)) == M
        P.check(row, sat)
        return len(row)

    A = {e for e in groups if e[0] % 3 != e[1] % 3}
    F = {e for e in groups if e[0] % 4 != e[1] % 4}
    count = [
        judge(A, True, True, True),
        judge(A - {(0, 1)}, False, True, True),
        judge(F, True, False, False),
        judge(set(combinations(range(4), 2)), False, True, False),
    ]
    print(
        "permissions, triple tests, required in four controls",
        8 * comb(V, 3),
        comb(T, 3),
        count,
    )


def quotient():
    # Two disjoint edge indicators per block, with retention probability
    # 2/3 on a cross-colour pair. An extra indicator at a single block
    # changes just the order-two quotient of the joint image.
    B = 48
    dist = Counter({(0, 0): 1})
    for _ in range(B):
        out = Counter()
        for (a, b), count in dist.items():
            for i, j in product((0, 1), repeat=2):
                out[(a + i) % 6, (b + i + 2 * j) % 6] += count * (5 - i) * (5 - j)
        dist = out
    mass = 81**B
    assert len(dist) == 18 and sum(dist.values()) == mass
    assert all(
        (a - b) % 2 == 0 and abs(18 * c - mass) * 4 < mass for (a, b), c in dist.items()
    )
    full = Counter()
    for (a, b), count in dist.items():
        full[a, b] += count * 5
        full[a, (b + 3) % 6] += count * 4
    assert len(full) == 36 and sum(full.values()) == mass * 9

    def effective(a, b):
        return B * int(bool((a + b) % 6 or 2 * b % 6)) + int(bool(3 * b % 6))

    w = Counter(effective(a, b) for a, b in product(range(6), repeat=2))
    assert w[0] == 1 and w[1] == 1
    for a in range(6):
        row = [full[a, b] for b in range(6)]
        assert min(row) * 10 > sum(row)
        assert sum(row[a % 2 :: 2]) * 9 == 5 * sum(row)
    print(
        "joint and residual support, character weights",
        len(full),
        len(dist),
        sorted(w.items()),
    )


if __name__ == "__main__":
    graphs()
    literal()
    quotient()
