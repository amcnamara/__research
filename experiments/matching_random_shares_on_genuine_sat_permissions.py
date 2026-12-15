"""Signed proper-clause checks for the random-share experiment on SAT labels."""

from itertools import combinations, product
from math import comb
from random import Random

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner
from three_named_cells_in_a_proper_sat_permission_grid import permission_index


def shares(z, n, rand):
    a, b = rand.getrandbits(n), rand.getrandbits(n)
    return a, b, z ^ a ^ b


def encode(v, abc, dense=False):
    n = 8 * comb(v, 3)
    assert all(0 <= a < 1 << n for a in abc)
    # Each old signed permission has its own six names.
    V = v + 6 * n + 2
    rows = []
    for i in range(n):
        x, y, z = decode_corner(v, i)
        p, q, r, w, k, d = range(v + 6 * i + 1, v + 6 * i + 7)
        for a, t in zip(abc, (p, q, r)):
            lit = t if a >> i & 1 else -t
            rows.extend(
                (lit, s * (V - 1), h * V) for s, h in product((-1, 1), repeat=2)
            )
        for u, t, b in ((p, q, w), (w, r, k)):
            # At each forbidden corner the clause has odd
            # negative count, i.e. an odd assignment of these three names.
            rows.extend(
                (s * u, h * t, -s * h * b) for s, h in product((-1, 1), repeat=2)
            )
        rows.extend(((k, x, d), (-d, y, z)))
    bits = {permission_index(V, row) for row in rows}
    assert len(bits) == len(rows) == 22 * n
    if dense:
        table = bytearray([1]) * (8 * comb(V, 3))
        for j in bits:
            table[j] = 0
        assert table.count(0) == len(bits)
        assert {i for i, b in enumerate(table) if not b} == bits
    decoded = [decode_corner(V, i) for i in bits]
    assert set(decoded) == {tuple(sorted(row, key=abs)) for row in rows}
    return V, bits, decoded


def solve(V, rows):
    # Pass only the decoded signed clauses. Decode negative indices explicitly.
    x = [z3.Bool(str(j)) for j in range(V + 1)]
    ops = {j: x[j] for j in range(1, V + 1)}
    ops.update({-j: z3.Not(x[j]) for j in range(1, V + 1)})
    f = z3.Solver()
    f.add([z3.Or(*(ops[t] for t in row)) for row in rows])
    ans = f.check()
    if ans == z3.unsat:
        return None
    assert ans == z3.sat
    m = f.model()
    word = sum(
        1 << (j - 1)
        for j in range(1, V + 1)
        if z3.is_true(m.eval(x[j], model_completion=True))
    )
    assert all(
        any(bool(word >> (abs(t) - 1) & 1) == (t > 0) for t in row) for row in rows
    )
    return word


def label(v, z, word):
    if word is None:
        return False
    return all(
        z >> j & 1
        or any(bool(word >> (abs(t) - 1) & 1) == (t > 0) for t in decode_corner(v, j))
        for j in range(8 * comb(v, 3))
    )


def catalogue():
    for v in (3, 4):
        n = 8 * comb(v, 3)
        examples = range(256) if v == 3 else (0, 1, (1 << n) - 1, 0xAF42FFFF)
        for seed in (37, 38):
            rand = Random(seed)
            accepted = 0
            for z in examples:
                V, bits, rows = encode(v, shares(z, n, rand), True)
                word = solve(V, rows)
                expected = any(label(v, z, a) for a in range(1 << v))
                assert (word is not None) == expected == label(v, z, word)
                accepted += expected
            print(
                "names, physical bits, seed, clauses, inputs, yes",
                V,
                8 * comb(V, 3),
                seed,
                len(bits),
                len(examples),
                accepted,
            )
        empty = (0, 0, 0)
        base = encode(v, empty)[1]
        impacts = set()
        for j in range(3 * n):
            abc = list(empty)
            abc[j // n] = 1 << (j % n)
            impact = base ^ encode(v, abc)[1]
            assert len(impact) == 8 and not impacts.intersection(impact)
            impacts |= impact
        assert base ^ encode(v, ((1 << n) - 1,) * 3)[1] == impacts


def cover(x, Y, width):
    # Minimise over subsets, not just the first few rows of each sample.
    W = [x ^ y for y in Y]
    for d in range(1, len(Y) + 1):
        for S in combinations(W, d):
            missing = (1 << width) - 1
            for w in S:
                missing &= w
            if not missing:
                return d
    raise AssertionError("even the full list misses a coordinate")


def separation():
    v = 6
    n = 8 * comb(v, 3)
    for seed in (37, 38):
        rand = Random(seed)
        # Requiring all clauses is NO. Releasing the all-negative corner
        # of each scope lets every old variable be one.
        old = sum(1 << j for j in range(0, n, 8))
        X = [shares(old, n, rand) for _ in range(16)]
        Y = [shares(0, n, rand) for _ in range(32)]
        for z, expected in ((X, True), (Y, False)):
            for triples in z:
                V, _, rows = encode(v, triples)
                assert (solve(V, rows) is not None) == expected

        def packed(triple):
            a, b, c = triple
            return a | (b << n) | (c << (2 * n))

        costs = [cover(x[0], [y[0] for y in Y], n) for x in X]
        exact = [cover(packed(x), [packed(y) for y in Y], 3 * n) for x in X]
        assert all(3 <= a <= b for a, b in zip(costs, exact))
        print(
            "sparse physical bits, seed, first-share minima, all-share minima",
            8 * comb(V, 3),
            seed,
            costs,
            exact,
        )


if __name__ == "__main__":
    catalogue()
    separation()
