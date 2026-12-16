"""A physical SAT slice: one parity times a five-site majority.

All signs on each triple are real input positions. Use actual stabilizing
clauses to impose the same ten syndrome values. Check both sides over
the whole slice. The table includes both rails of intermediate XORs.
"""

from itertools import combinations, product
from math import comb

import z3
from removing_a_one_sided_response_before_charging_a_product import peel
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public


def fixed():
    F = []
    out = 6
    for aux, i in enumerate((8, 10, 12, 14), 16):
        # Signed clauses for out XOR i XOR aux = 0
        for s, t, u in product([-1, 1], repeat=3):
            if s * t * u < 0:
                F.append((s * out, t * i, u * aux))
        out = aux
    for j, (p, q, r) in enumerate(combinations(range(1, 6), 3)):
        for k, s in enumerate((1, -1)):
            aux = 20 + 2 * j + k
            F.extend([(s * out, s * p, aux), (-aux, s * q, s * r)])
    return {public(42, C) for C in F}


def actual():
    D = Permissions(42)
    S = z3.Solver()
    S.add(D.install(fixed()))
    units = []
    for i in range(1, 16):
        units.append(
            [
                {
                    public(42, (s * i, a * 40, b * 41))
                    for a, b in product((-1, 1), repeat=2)
                }
                for s in (-1, 1)
            ]
        )
    # The positive literal on 42 satisfies all corrections.
    aux = [public(42, (i, 40, 42)) for i in range(6, 16)]
    assert (
        len(fixed() | set(aux) | set().union(*(u for pair in units for u in pair)))
        == 56 + 10 + 120
    )
    pin = [[z3.And(*D.install(z)) for z in pair] for pair in units]
    corr = [D.install([z])[0] for z in aux]
    seen = bytearray(32768)
    table = []
    for j in range(32768):
        bits = [j >> k & 1 for k in range(15)]
        fix = [P[t] for P, t in zip(pin, bits, strict=True)]
        more = [corr[k] for k in range(10) if sum(bits[5 : 6 + k]) % 2]
        status = S.check(*(fix + more))
        parity = (j & (341 << 5)).bit_count() % 2
        majority = (j & 31).bit_count() >= 3
        want = parity ^ majority
        assert status == (z3.sat if want else z3.unsat)
        seen[j] = want
        if j < 32:
            table.append(want)
    assert sum(seen) == 16384 and sum(table) == 16
    print("printed permissions", 8 * comb(42, 3), len(seen), sum(seen), flush=True)
    return int.from_bytes(
        bytes(
            sum(z << k for k, z in enumerate(seen[i : i + 8]))
            for i in range(0, len(seen), 8)
        ),
        "little",
    )


def signals():
    size = 32768
    U = (1 << size) - 1
    X = actual()
    Y = U ^ X
    data = [U // ((1 << (1 << k)) + 1) << (1 << k) for k in range(15)]
    # Duplicate columns, constants and complements removed. The raw
    # permissions from unit clauses supply both signs of each data site.
    D = set(data) | {0}
    acc = 0
    for t in data[5:]:
        for a, b in product([0, U], repeat=2):
            D.add((acc ^ a) & (t ^ b))
        acc ^= t
        D.add(acc)
    D.update({g ^ U for g in D})
    assert all((g & X).bit_count() == (g & Y).bit_count() for g in D)
    pairs = 0
    for g, h in combinations(D, 2):
        assert (g & h & X).bit_count() == (g & h & Y).bit_count()
        pairs += 1
    print("actual signals, distinct pairs", len(D), pairs, flush=True)
    base = [U] + data
    acc = 0
    for t in data[5:]:
        base.append(acc & t)
        acc ^= t
    A, B, log = peel(base, 2, X, Y)
    assert A == X and B == Y
    # A constant sign, a singleton or a prefix contains the whole
    # Walsh support of each gate in this particular forward XOR.
    s = {0} | {1 << i for i in range(10)} | {(1 << i) - 1 for i in range(1, 11)}
    T = {p ^ q for p in s for q in s}
    assert not any((t ^ 341) in T for t in T)
    print("binary quadratic span", log, "odd-field frequencies", len(T))
    # On each fixed ten-bit assignment, degree three certifies a side
    # by any three equal majority bits. Degree two does not suffice.
    U5 = (1 << 32) - 1
    left = sum(1 << i for i in range(32) if i.bit_count() <= 2)
    little = [U5] + [U5 // ((1 << (1 << k)) + 1) << (1 << k) for k in range(5)]
    assert peel(little, 2, left, U5 ^ left)[:2] == (left, U5 ^ left)
    assert peel(little, 3, left, U5 ^ left)[:2] == (0, 0)
    print("after fixing all ten parity sites, two vs three")


if __name__ == "__main__":
    signals()
