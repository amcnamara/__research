"""Adversarial weights on the same signed roots.

All rows are tested after a sign and order change. The rule for two
choices keeps one stochastic bit before the late question. The odd
equation concerns only diagonal cuts of this short instance.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from unittest.mock import patch

import one_choice_from_a_retained_bin_after_the_public_coefficients as signed
from stopping_a_dialogue_before_the_address_changes_its_hit_rate import transform


def check(labels, probes, keys, physical):
    root = [signed.retain(C, probes) for C in keys]
    assert root == list(range(8)) * 4
    # Precommitted pair of indices. The reader only knows the bit kept,
    # and can answer the identity question after the public draw.
    precommitted = (1, 3)

    def retain(x, coin):
        return 1 if x == 1 else 0 if x == 3 else coin

    records = [[retain(x, c) for c in (0, 1)] for x in root]
    assert Counter(y for z in records for y in z) == {0: 32, 1: 32}
    assert sum(a != b for a, b in records) == 24
    info = 1 - F(24, 32)
    assert info == F(1, 4)

    signs = [[1 - 2 * signed.parity(a & v) for v in labels] for a in range(256)]

    def read(a, j):
        return 1 - 2 * (sum((a >> i) & 1 for i in physical[j]) & 1)

    assert all(
        read(a, j) == signs[a][z] for a in range(256) for j, z in enumerate(root)
    )

    # Recover the odd relation and one witness report for every single miss.
    relations = [
        v
        for v in range(1, 256)
        if all(
            sum((v >> i) & 1 for i, e in enumerate(s) if e < 0) % 2 == 0 for s in signs
        )
    ]
    assert relations == [218]
    basis = [i for i in range(8) if relations[0] >> i & 1]
    assert len(basis) == 5
    misses = {s.index(1): a for a, s in enumerate(signs) if sum(s) == -6}
    assert set(basis) == misses.keys()
    assert max(-sum(s) for s in signs) == 6

    # A column is the law conditional on the pricing mask failing.
    # A mixed price uses normalized columns. Each of the five indicated
    # columns is a single root; the primal response equalizes them.
    at = lambda a, d: F(
        -sum(y for x, y in zip(signs[d], signs[a]) if x == 1), signs[d].count(1)
    )
    primal = min(sum(at(a, d) for a in misses.values()) / 5 for d in range(256))
    dual = max(sum(at(a, d) for d in misses.values()) / 5 for a in range(256))
    assert primal == dual == F(3, 5)
    for j, idx in enumerate(root):
        for t in records[j]:
            assert read(misses[precommitted[t]], j) == -1
    print("code", relations, basis, misses, "score", primal, dual, "retained", info)

    # Do not independently replace the two factors when both are quadratic.
    f = [1 - 2 * ((i & 3) == 3) for i in range(256)]
    sq = [v * v for v in transform(f)]
    assert sum(sq) == 256**2
    checked = 0
    for i, t in enumerate(labels):
        delta = [f[x] * f[x ^ t] for x in range(256)]
        for m in range(256):
            v = sum(c * signs[a ^ m][i] for a, c in enumerate(sq))
            assert v == sum(delta) * 256 * signs[m][i]
            checked += 1
        assert sum(x * x for x in delta) == 256
    # A real change in this very list.
    i = next(i for i, t in enumerate(labels) if t & 3 == 1)
    delta = [f[x] * f[x ^ labels[i]] for x in range(256)]
    assert sum(delta) == 0 and sum(x * x for x in delta) == 256
    print("shared base", checked, "nonfactorizing", i, labels[i])


def fractional():
    # One group. Compare a fixed report, a symmetrized price, and
    # rounding that price to whole-group actions.
    def factor(n, a, r):
        return F(
            sum((-1) ** i * comb(a, i) * comb(n - a, r - i) for i in range(r + 1)),
            comb(n, r),
        )

    dis = 0
    worst = (F(), ())
    for n in range(2, 25):
        for a, b in product(range(n + 1), repeat=2):
            p = [
                (a + b - 2 * i, F(comb(a, i) * comb(n - a, b - i), comb(n, b)))
                for i in range(max(0, a + b - n), min(a, b) + 1)
            ]
            assert sum(x for _, x in p) == 1
            mean = sum(z * x for z, x in p)
            assert mean == a + b - F(2 * a * b, n)
            var = sum((z - mean) ** 2 * x for z, x in p)
            assert var <= 4 * min(a, n - a)
            for r in range(n + 1):
                v = sum(factor(n, z, r) * x for z, x in p)
                assert v == factor(n, a, r) * factor(n, b, r)
                w = (1 - F(b, n)) * factor(n, a, r) + F(b, n) * factor(n, n - a, r)
                worst = max(worst, (v - w, (n, a, b, r)))
                dis += 1
    assert worst[0] > 0
    # On a fixed visit distribution pointwise domination fails.
    print("fractional", dis, "largest signed loss", worst)


if __name__ == "__main__":
    with patch.object(signed, "compare", check):
        signed.main()
    fractional()
