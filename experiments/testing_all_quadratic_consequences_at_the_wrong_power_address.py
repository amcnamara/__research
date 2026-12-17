"""False address trials with a ternary residual that has no quadratic lines.

The lower bound at scale uses graph expansion. For the finite signed
check, distinct cubic leading monomials suffice at degree three.
"""

from itertools import product
from random import Random
from unittest.mock import patch

import checking_the_old_clauses_under_every_proposed_power_address as old
from checking_signed_cube_substitutions_in_the_old_measurements import (
    clause_on,
    exclude_except,
)
from comparing_all_graded_rows_of_the_old_measurement_test import Cube
from testing_unequal_private_dimensions_on_two_signed_words import CORE


def false(c, x):
    return all(((x >> (abs(i) - 1)) & 1) == (i < 0) for i in c)


def encode(seed, paired):
    assert paired
    a = 4
    ordinary = list(range(5, 57, 2))
    states = ordinary[:6]
    split = ordinary[6:]
    final = list(range(57, 67))
    n = final[-1]
    complements = [x + 1 for x in ordinary]
    rng = Random(seed)
    columns = [rng.getrandbits(25) for _ in range(n + 1)]
    V = [0] * (n + 1)
    M = V.copy()
    V[a] = 3
    word = (1, 1, 0)
    for j, b in enumerate(word, 1):
        V[j] = old.ALL * b
    rows = exclude_except(word)
    for j, x in enumerate(states):
        M[x] = 1 << j
    for z, c in zip(split, CORE, strict=True):
        l, r, t = clause_on(c, states)
        rows.extend([(a, l, z), (-z, r, t)])
        M[z] = M[abs(l)]
        V[z] = old.SYN if l > 0 else 0
    for x, y in zip(ordinary, complements, strict=True):
        columns[y] = columns[x]
        V[y] = V[x]
        M[y] = M[x]
    for x in ordinary + complements + final:
        rows.extend(old.early.ternary((-a, -x), n))
    change, r = old.combine([old.fold(columns[x]) for x in final])
    assert r == 5
    at_zero = old.fold(columns[0] ^ columns[1] ^ columns[2])
    for z, t in enumerate(old.PAIRS):
        for j in old.early.ones(change(z ^ at_zero)):
            V[final[j]] |= t
    return CORE, columns, V, M, rows


def verify():
    assert all(any(false(c, x) for c in CORE) for x in range(64))
    for d in (3, 4):
        space = Cube(6, d)
        rows = space.close([space.clause(c) for c in CORE])
        if d == 3:
            assert len(rows) == len(CORE) == 20
            assert all(i >= space.start[3] for i in rows)
        else:
            assert 0 in rows
        print("degree", d, "profile", space.profile(rows), "refuted", 0 in rows)
    # Old graph positive control for constant Gram rank. Each formal
    # column has indicators at its three holes. Pair products vanish
    # off diagonal, and the column sum is one.
    G = old.graph(8)
    space = Cube(old.N, 3)
    lines = space.close([space.clause(c) for c in old.base(G)[0]])

    def member(v):
        while v:
            i = v.bit_length() - 1
            if i not in lines:
                return False
            v ^= lines[i]
        return True

    def overlap(i, j):
        v = int(i == j)
        for a, b in product(range(3), repeat=2):
            if G[i][a] == G[j][b]:
                v ^= space.mul(space.mul(1, 3 * i + a), 3 * j + b)
        return v

    assert all(member(overlap(i, j)) for i, j in product(range(9), repeat=2))
    assert 0 not in lines
    print("graph cubic unrefuted, 81 entries force rank 9 with 8 rows")
    with patch.object(old, "encoding", encode):
        for seed in (37, 38):
            V, M, (rows, _, z, _), rem = old.make(seed, True)
            assert max(x.bit_count() for x in M) == 1
            assert rem == CORE
            assert old.check(rows, list(range(len(V))), V, M, rem) == 20
            print("early", seed, z, len(rows), flush=True)


if __name__ == "__main__":
    from sys import argv

    verify()
    if "--full" in argv:
        with patch.object(old, "encoding", encode):
            for seed in (37, 38):
                old.signed(seed, True)
