"""Match the inclusion moments and check a failed small signed premise."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

from retaining_a_chosen_signed_response_while_pricing_the_fresh_cut import D, bit, old


def solve(a):
    for j in range(len(a)):
        assert a[j][j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i, row in enumerate(a):
            if i != j:
                a[i] = [x - row[j] * y for x, y in zip(row, a[j], strict=True)]
    return [row[-1] for row in a]


def reweight():
    # Uniform initial bits independent of the toggle, including zero.
    # An exact reduced moment check, without a claim of public recovery.
    d, r = 20, 6
    A = 1023
    data = []
    for s in combinations(range(d), r):
        v = sum(1 << i for i in s)
        if (v & A).bit_count() % 2 == 0:
            data.append((v, 4 + (v & 1)))
    total = sum(w for _, w in data)
    pairs = [sum(1 << i for i in s) for s in combinations(range(d), 2)]

    # Use orbits of a marked site and the remaining two classes.
    def kind(mask):
        return (mask & 1, (mask & A).bit_count())

    kinds = sorted(set(map(kind, pairs)))
    mu = F(comb(r, 2), comb(d, 2))
    mat = []
    entries = []
    for v, w in data:
        members = [p for p in pairs if v & p == p]
        c = Counter(map(kind, members))
        entries.append((v, w, members, [c[t] for t in kinds]))
    for i, t in enumerate(kinds):
        row = [
            F(sum(w * f[i] * f[j] for _, w, _, f in entries), total)
            for j in range(len(kinds))
        ]
        row.append(
            mu * sum(kind(p) == t for p in pairs)
            - F(sum(w * f[i] for _, w, _, f in entries), total)
        )
        mat.append(row)
    beta = solve(mat)
    all_mass = F(0)
    sums = Counter()
    changes = []
    for _, w, members, f in entries:
        change = 1 + sum(x * y for x, y in zip(beta, f, strict=True))
        assert change > 0
        changes.append(change)
        prob = F(w, total) * change
        all_mass += prob
        for p in members:
            sums[p] += prob
    assert all_mass == 1 and all(sums[p] == mu for p in pairs)
    one = F(r, d)
    assert F(sum(w * (v & 1) for v, w in data), total) > one
    assert 2 * one - 2 * mu == F(42, 95)
    # The coefficient of the full identity summand in the expansion.
    for j in range(3):
        expected = F(comb(d - 4 + j, r - 4 + j), comb(d, r))
        assert expected == sum(
            F(comb(j, i) * comb(d - 4, r - 4 + i), comb(d, r)) for i in range(j + 1)
        )
    print("balanced", len(data), len(pairs), min(changes), max(changes), mu, flush=True)


def signed():
    body, _ = old.circuit(400, source=lambda: old.make_source(0, 506))
    n, rows = body.full()
    perm, signed = old.rename(n, rows, Random(2356))
    ids = {abs(perm[j]) for j in range(36, 40)}
    pad = {abs(perm[j]) for j in (1, 2)}
    indexes = [
        i
        for i, row in enumerate(signed)
        if any(abs(v) in ids for v in row) and all(abs(v) in ids | pad for v in row)
    ]
    assert len(indexes) == 16
    A = 90
    agree = []
    for value in range(8):
        source, true, key, _ = old.make_source(value, 506)
        moved = {j + 36 for j in range(3) if value >> j & 1}
        assert sum(tuple(a) != tuple(b) for a, b in zip(source, rows)) == 4 * len(moved)
        change = {abs(perm[j]) for j in moved}
        R = signed.copy()
        for i in indexes:
            R[i] = tuple(-s if abs(s) in change else s for s in signed[i])
        lo, hi = (old.relabel(v, perm) for v in body.pair(true))
        assert old.satisfied(R, lo, hi)
        del R
        toggle = sum(
            (bit(lo, perm[body.tags[j, j]]) ^ bit(hi, perm[body.tags[j, j]])) << j
            for j in range(8)
        )
        assert toggle == D[key % 8]
        assert sum(old.parity((A ^ (1 << j)) & toggle) for j in range(8)) == 4
        if old.parity(A & toggle) == 0:
            agree.append(toggle)
            assert old.parity((A ^ 4) & toggle) == 1
    assert sorted(agree) == [60, 102]
    print("signed", n, len(rows), sorted(agree), flush=True)


if __name__ == "__main__":
    reweight()
    signed()
