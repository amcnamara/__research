"""Check the two interpolations used to carry an earlier rejection.

The cycle is a small analogue with EXACT integer transfer products, not
an estimate of the large graph. The degree-nine checks are separate.
"""

from itertools import combinations, product
from math import comb, prod
from random import Random

from releasing_one_vertex_of_a_programmed_matching import graph


def signed_table(m, orientation):
    """All entries for small arity, including every high-corner correction."""
    size = len(orientation)
    assert m % 2 == 1 and m > size
    buckets = [[] for _ in range(m)]
    weight = {}
    for labels in product(range(m), repeat=size):
        delta = sum(x * u for x, u in zip(labels, orientation, strict=True))
        buckets[(delta - 1) % m].append(labels)
        weight[labels] = (-1) ** sum(labels)
    for z in range(m - 1, size - 1, -1):
        for key in buckets[z]:
            old = weight[key]
            if not old:
                continue
            for a in product(range(2), repeat=size):
                j = tuple(
                    (x - u * b) % m for x, u, b in zip(key, orientation, a, strict=True)
                )
                weight[j] -= old * (-1) ** sum(a)
    for z in range(size, m):
        assert all(not weight[k] for k in buckets[z])
    for key in weight:
        for i, y in enumerate(key):
            if y:
                continue
            assert sum(weight[key[:i] + (x,) + key[i + 1 :]] for x in range(m)) == (
                -1
            ) ** sum(key)
    assert sum(weight.values()) == 1
    return weight


def compressed(n):
    # Independent projected check at arity nine. Stream the signed product
    # by its offset sum and keep the first label. A decrement of j sites
    # changes that sum by j even across a modular wrap.
    m = (1 << (9 * n + 1).bit_length()) - 1
    for d in (1, -1):
        z = [0] * m
        z[0] = 1
        for _ in range(8):
            z = [
                sum(z[(j - d * k) % m] * (-1) ** k for k in range(m)) for j in range(m)
            ]
        weight = [
            [(-1) ** a * z[(t + 1 - d * a) % m] for a in range(m)] for t in range(m)
        ]
        for t in range(m - 1, 8, -1):
            save = weight[t].copy()
            for r in range(9):
                adjust = comb(8, r) * (-1) ** r
                for a, u in enumerate(save):
                    weight[t - r][a] -= adjust * u
                    weight[t - r - 1][(a - d) % m] += adjust * u
        assert all(not any(row) for row in weight[9:])
        assert [sum(col) for col in zip(*weight, strict=True)] == [
            (-1) ** a for a in range(m)
        ]
    print("nine ports, one-label marginals", n, m, flush=True)


def matmul(A, B):
    return [
        [
            sum(a * b for a, b in zip(row, col, strict=True))
            for col in zip(*B, strict=True)
        ]
        for row in A
    ]


def layers(positive):
    # Nine vertices. Every divergence must be 1 or 2 modulo 19.
    # Use one transfer for each checked vertex, another for a release.
    n, m = 9, 19
    w = [1 if positive else (-1) ** a for a in range(m)]
    den = m if positive else 1
    scale = 2 * m if positive else 1
    Q = signed_table(m, (-1, 1))
    check = [
        [
            (m * int((b - a) % m in (1, 2)) if positive else w[a] * Q[a, b])
            for b in range(m)
        ]
        for a in range(m)
    ]
    skip = [[scale * w[b] // den for b in range(m)] for _ in range(m)]
    assert (
        matmul(check, skip)
        == matmul(skip, check)
        == [[v * scale for v in row] for row in skip]
    )
    B = (0, 1, 3, 5, 7)
    W = [a for r in range(3) for a in combinations(B, r)]
    coeff = [(-1) ** (2 - len(a)) * comb(len(B) - len(a) - 1, 2 - len(a)) for a in W]
    assert sum(coeff) == 1

    # Weight of every triple of successive labels, via the full ring.
    # Integrate out seven other vertices. No small-closure premise used.
    def projected(i, omitted):
        T = [skip if j % n in omitted else check for j in range(i, i + n)]
        A = T[2]
        for row in T[3:]:
            A = matmul(A, row)
        return [
            T[0][a][b] * T[1][b][c] * A[c][a] for a, b, c in product(range(m), repeat=3)
        ]

    for i in range(n):
        full = [0] * (m**3)
        want = [
            w[a] * check[a][b] * check[b][c] * scale ** (n - 2) // den
            for a, b, c in product(range(m), repeat=3)
        ]
        assert sum(want) == scale**n
        for c, v in zip(coeff, W, strict=True):
            q = projected(i, set(B) - set(v))
            assert sum(q) == scale**n
            full = [x + c * y for x, y in zip(full, q, strict=True)]
        assert full == want
        # A single exception INSIDE the projection does not restore its rows.
        single = projected(i, {i})
        assert single != want and sum(single) == scale**n
        assert all(x == 0 for x in projected(i, set()))
    print(
        "restored", "positive" if positive else "integer", len(W), n * m**3, flush=True
    )


def masks():
    rng = Random(1854)
    count = 0
    for ell in (2, 3, 4, 5):
        guard = list(product(range(2), repeat=2 * ell))
        for rank in range(ell):
            for _ in range(5):
                rows = [[rng.randrange(3) for _ in range(ell)] for j in range(rank)]
                # One term after choosing an entry of the small signed table.
                # Each raw label can have an arbitrary two-guard truth table.
                pieces = [
                    (rng.randrange(2 * ell), rng.randrange(2 * ell), rng.randrange(16))
                    for _ in range(ell - rank - 1)
                ]

                def value(u, pieces=pieces):
                    return prod((z >> (u[i] + 2 * u[j])) & 1 for i, j, z in pieces)

                got = 0
                for u in guard[1:]:
                    if all(
                        sum(c * u[i] for i, c in enumerate(row + row)) % 3 == 0
                        for row in rows
                    ):
                        got -= (-1) ** sum(u) * value(u)
                assert (got - value(guard[0])) % 3 == 0
                count += 1
            # At equality the indicator of all the remaining pairs being
            # zero is supported at the origin after the rank restriction.
            assert (
                sum(
                    all(u[j] + u[j + ell] == 0 for j in range(rank))
                    * prod(int(u[j] == u[j + ell] == 0) for j in range(rank, ell))
                    for u in guard
                )
                == 1
            )
    print("guard interpolation", count, flush=True)


def cut():
    # Actual 9-regular graph on 18 vertices. Compute the optimization
    # independently by exhausting sets in the small half.
    n = 18
    E = graph(3)
    I = [sum(1 << e for e, p in enumerate(E) if i in p) for i in range(n)]
    assert all(x.bit_count() == 9 for x in I)
    options = []
    for t in range(1 << n):
        size = t.bit_count()
        if size <= n // 2:
            z = 0
            for i in range(n):
                if t >> i & 1:
                    z |= I[i]
            assert 10 * z.bit_count() >= 47 * size
            options.append((2 * z.bit_count() - 9 * size, t, z))
    rng = Random(1854)
    count = 0
    for v in range(n):
        p = [e for e in range(len(E)) if I[v] >> e & 1]
        rng.shuffle(p)
        old = 0
        A = 0
        for e in p[:7]:
            A |= 1 << e
            best = min(b - 2 * (A & z).bit_count() for b, t, z in options)
            U, inc = 0, 0
            for b, t, z in options:
                if b - 2 * (A & z).bit_count() == best:
                    U |= t
                    inc |= z
            assert U & old == old and U.bit_count() <= n // 2
            assert 2 * (inc & ~A).bit_count() - 9 * U.bit_count() == best
            assert all(
                bool((inc | A) & i == i) == bool(U >> j & 1) for j, i in enumerate(I)
            )
            old = U
            seen = U
            seen |= (1 << n) - 1 - seen & -((1 << n) - 1 - seen)
            for _ in range(n):
                for k, (a, b) in enumerate(E):
                    if (inc | A) >> k & 1:
                        continue
                    if seen >> a & 1 or seen >> b & 1:
                        seen |= (1 << a) | (1 << b)
            assert seen == (1 << n) - 1
            count += 1
    print("actual cuts", len(options), count, flush=True)


if __name__ == "__main__":
    for d in (2, 3, 4):
        for sign in (1, -1):
            signed_table(11, (sign,) * d)
    print("literal tables", 6, flush=True)
    compressed(2)
    compressed(8)
    layers(False)
    layers(True)
    masks()
    cut()
