"""Test pointwise modulation by a polynomial on the actual root coordinates.

At length eight impose one relation, the degree-two specialization. All
aggregate signs and their overflow corrections are computed by integer sums.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random
from unittest.mock import patch

from adding_three_crossing_sums_to_the_signed_root_question import (
    flip,
    groups,
    incidence,
    key,
    late,
    old,
    parity,
    read,
    scan,
)


def sign(bit):
    return 1 - 2 * bit


def poly(p, z):
    return p >> z & 1


def terms(p, codes):
    # p(x+y+z) = p(x+y) + p(y+z) + p(z+x) + p(x) + p(y) + p(z) + p(0)
    # for every degree-two polynomial. Three outputs need two pieces each.
    return sum(
        (poly(p, r ^ codes[(i + 1) % 3]) ^ poly(p, r)) << i for i, r in enumerate(codes)
    ) | (poly(p, 0) << 3)


def law(labels, degree_two=True, no_constant=False, zero_fallback=False):
    # One proposed table and one dyadic weight trial. Fall back to a
    # uniform independent constant polynomial on rejection, unless disabled.
    tables = [
        v
        for v in range(256)
        if (not degree_two or not parity(v)) and (not no_constant or not (v & 1))
    ]
    totals = [[0] * 8 for _ in range(8)]
    seen = Counter()
    for a in range(256):
        col = [sign(parity(a & l)) for l in labels]
        vals = [0] * 8
        den = 0
        for p in tables:
            responses = [sign(poly(p, j)) for j in range(8)]
            S = sum(c * r for c, r in zip(col, responses))
            W = (6 - S) ** 8
            assert W < 1 << 31
            den += W
            for i, v in enumerate(responses):
                vals[i] += v * W
        seen[den] += 1
        for i, row in enumerate(totals):
            for j, c in enumerate(col):
                row[j] += (
                    vals[i] + (len(tables) * (1 << 31) - den if zero_fallback else 0)
                ) * c
    unit = 256 * len(tables) * (1 << 31)
    assert all(sum(sign(parity(a & l)) for a in range(256)) == 0 for l in labels)
    return [[F(v, unit) for v in row] for row in totals], seen


def reduced():
    # The 64 signs coming from a degree-five draw have one relation.
    # Measure its cumulative effect, including the one-point moment.
    for j in [4, 16, 31, 32, 33, 64]:
        R = 64
        table = []
        for residue in range(2):
            mass = 0
            first = 0
            for count in range(residue, 65, 2):
                S = 64 - 2 * count
                w = comb(64, count) * (R - S) ** (2 * j)
                mass += w
                first += w * S
            table.append((mass, F(first, 64 * mass)))
        assert (table[0][0] == table[1][0]) == (j < 32)
        assert (table[0][1] == table[1][1]) == (j < 32)
        print(
            "relation",
            j,
            *(float(t[1]) for t in table),
            float(abs(table[0][1] - table[1][1])),
        )
    # Independent signs on the whole three-bit cube give this coefficient.
    return F(
        sum(comb(8, i) * (2 * i - 2) ** 8 * (8 - 2 * i) for i in range(9)),
        8 * 256 * (1 << 31),
    )


def check_public(n, rows, independent):
    names, B, clauses, diff = read(n, rows)
    loops = incidence(n, rows)
    edges = scan(rows, loops, diff)
    values = [
        sum(((diff[t] >> j) & 1) << i for i, t in enumerate(loops)) for j in range(32)
    ]
    queries, index, labels = groups(values, B)
    oldset = old.restore(clauses)
    right = key.right_inverse(names, B)
    rowsQ = []
    for query in queries:
        row = 0
        for j in key.bits(query):
            row ^= B[j]
        rowsQ.append(row)
    print("labels", labels, "Q weights", [r.bit_count() for r in rowsQ], flush=True)
    first, seen = law(labels)
    plain, nom = law(labels, False)
    restored, err = law(labels, True, True)
    assert all(restored[i][i] == first[i][i] for i in range(8))
    assert Counter(
        v for i, row in enumerate(restored) for j, v in enumerate(row) if i != j
    ) == Counter({0: 54, F(1575, 4194304): 2})
    assert {
        (i, j)
        for i, row in enumerate(restored)
        for j, v in enumerate(row)
        if v and i != j
    } == {(2, 5), (5, 2)}
    bad, _ = law(labels, True, True, True)
    assert len(seen) == 2 and len(nom) == 1
    assert first == plain
    assert all(
        a == (independent if i == j else 0)
        for i, row in enumerate(first)
        for j, a in enumerate(row)
    )
    assert all(not a for a in bad[0])
    assert all(
        v == restored[i][j] - restored[0][j]
        for i, row in enumerate(bad)
        for j, v in enumerate(row)
    )
    print(
        "degree two masses",
        seen,
        "free",
        nom,
        "no constant",
        err,
        "wanted",
        independent,
        "no constant row",
        bad[0],
    )
    blocks = [sum(1 << j for j in range(i, len(names), 3)) for i in range(3)]
    probe = max((b | c).bit_count() for b, c in combinations(blocks, 2))
    assert probe == 25
    eligible = []
    for triple in combinations(loops, 3):
        edges_used = [edges[p] for p in combinations(sorted(triple), 2)]
        eligible.append(
            [
                sum((diff[v] >> k & 1) << i for i, v in enumerate(triple))
                | ((sum(diff[v] >> k & 1 for v in edges_used) % 2) << 3)
                for k in range(32)
            ]
        )
    pads = [i for i in range(16) if parity(i) == 0]
    # Keep the diagonal in every trial, including weight rejection.
    assert {sum(sign(parity(a & r)) for r in pads) for a in range(16)} == {0, 8}
    counts = Counter()
    wrong = Counter()
    for k in range(32):
        x = sum((right[t] >> k & 1) << i for i, t in enumerate(names))
        assert key.key(x, B) == k
        got = old.restore(flip(clauses, x ^ oldset))
        assert got == x
        codes = [
            sum(parity(r & got & b) << i for i, r in enumerate(rowsQ)) for b in blocks
        ]
        z = index[k]
        assert z == codes[0] ^ codes[1] ^ codes[2]
        for p in range(256):
            if parity(p):
                continue
            bits = terms(p, codes)
            assert parity(bits) == poly(p, z)
            for a in range(16):
                actual = sum(sign(parity((bits ^ r) & a)) for r in pads)
                demand = 8 if not a else (8 * sign(poly(p, z)) if a == 15 else 0)
                assert actual == demand
        for table, counts0 in [(first, counts), (bad, wrong)]:
            # Inactive packets cost zero on averaging a. There are eight
            # spare slots in the 6-bit selector, giving a uniform mask.
            signs = [
                sum(int(sets[j] == 15) * table[z][index[j]] for sets in eligible) / 64
                for j in range(32)
            ]
            counts0[F(1, 2) - signs[k] / 2, F(1, 2) - sum(signs) / 64] += 1
    ideal = (F(1, 2) - independent / 32, F(1, 2) - independent / 256)
    print("reads", probe, "true,substitute", counts, "omitting constant", wrong)
    assert counts == Counter({ideal: 32})
    assert wrong[F(1, 2), F(1, 2)] >= 4
    return names, oldset, diff, key.key(oldset, B)


def signed(independent):
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        circuit, w = late.circuit(400, source=lambda: data)
    n, rows = circuit.full()
    words = circuit.pair(w)
    del circuit
    perm, R = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(R), flush=True)
    names, x, diff, k = check_public(n, R, independent)
    a, b = [late.relabel(i, perm) for i in words]
    assert late.satisfied(R, a, b)
    assert sum(((a >> (i - 1)) & 1) << j for j, i in enumerate(names)) == x
    assert a ^ b == sum(1 << (i - 1) for i, d in diff.items() if d >> k & 1)


if __name__ == "__main__":
    import sys

    for inp in range(512):
        code = [inp >> (3 * i) & 7 for i in range(3)]
        for p in range(256):
            if not parity(p):
                assert parity(terms(p, code)) == poly(p, code[0] ^ code[1] ^ code[2])
    expected = reduced()
    if "--signed" in sys.argv:
        signed(expected)
