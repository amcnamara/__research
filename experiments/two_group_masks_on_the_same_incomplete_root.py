"""Compare the two objectives with one answer and a partial root.

The old processor sees only its signed local clauses, measured rows and
two algebraic normal forms. All evaluation at true/fresh addresses is
after fixing the policy. The three-bit high table is a reduced test.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
from sys import argv
from unittest.mock import patch

from a_reply_on_one_of_the_affine_rows_in_the_signed_table import (
    flip,
    get_tables,
    key,
    late,
    old,
    parity,
    row,
)


def moments(n, alpha, beta, rho):
    """All integer multinomial powers for two-coordinate step D=(A-B)/2."""
    center = (alpha - beta) / 2
    p = (1 - rho) / 2
    weights = [(p - center) / 2, 1 - p, (p + center) / 2]
    assert min(weights) >= 0 and sum(weights) == 1
    v = [F(1)]
    for _ in range(n):
        new = [F(0)] * (len(v) + 2)
        for j, u in enumerate(v):
            for h, w in enumerate(weights):
                new[j + h] += u * w
        v = new
    direct = sum(abs(F(j - n, n)) * x for j, x in enumerate(v)) - (alpha + beta) / 2
    match = sum(abs(F(j - n, n) - center) * x for j, x in enumerate(v))
    return direct, match


def ideal(M, r, bits):
    """Optimize over the counts on the high alphabet, including overlaps."""

    def power(j):
        return F(M - 2 * j, M) ** r

    powr = [power(j) for j in range(M + 1)]
    pairs = []
    for a in range(M // 2 + 1):
        for b in range(a, M // 2 + 1):
            for t in range(a + 1):
                pairs.append((a, b, t, powr[a], powr[b], powr[a + b - 2 * t]))
    for z in range(bits):
        n = 1 << z
        v = F(comb(2 * n, n), 4**n)
        bestA = max(
            (moments(n, al, be, rho)[0], a, b, t) for a, b, t, al, be, rho in pairs
        )
        bestB = max(
            (moments(n, al, be, rho)[1], a, b, t) for a, b, t, al, be, rho in pairs
        )
        assert bestA[0] == v
        print("ideal", M, r, n, len(pairs), v, "contrast", bestB)
        if M >= 8:
            assert bestB[0] > v
    # Exact check near the first large-mask plateau, avoiding the table search.
    M1, r1 = 512 * 128, 256
    a = min(range(M1 // 2), key=lambda i: abs(F(M1 - 2 * i, M1) ** r1 - F(1, 2)))
    al = F(M1 - 2 * a, M1) ** r1
    rr = F(2 * (a & 1), M1) ** r1
    actual, val = moments(1, al, F(), rr)
    assert val > F(56249, 100000) and actual < F(3, 10)
    print("longer walk", a, float(actual), float(val))


def transform(table):
    a = list(table)
    r = 1
    while r < len(a):
        for j in range(len(a)):
            if j & r:
                a[j] ^= a[j ^ r]
        r *= 2
    return tuple(a)


def sender(clauses):
    x = old.restore(clauses)

    def answer(question):
        rows, A, B, center = question
        v = sum(parity(w & x) << i for i, w in enumerate(rows))
        return decide(v, len(rows), A, B, center)

    return answer


def decide(v, r, A, B, center):
    # Evaluate the ANFs at all completions of the observed pattern.
    def sign(poly, z):
        return 1 - 2 * (sum(c for a, c in enumerate(poly) if not (a & ~z)) % 2)

    sums = [sign(A, z) - sign(B, z) for z in range(8)]
    margin = sum(sums[v :: 1 << r]) * (1 << r) - (sum(sums) if center else 0)
    return int(margin > 0)


def signed_policy(J, index, B, clauses, loops):
    assert len(J) == len(loops) == 8
    probes = [
        row(
            B,
            next(
                q
                for q in range(1, 32)
                if all(parity(q & i) == (index[i] >> t & 1) for i in range(32))
            ),
        )
        for t in range(3)
    ]
    ask = sender(clauses)
    ans = []
    expected = [
        ((F(3, 8), F(21, 64)), (F(3, 8), F(52029, 131072))),
        ((F(9, 32), F(27, 128)), (F(8653, 32768), F(34173, 131072))),
        ((F(105, 512), F(105, 1024)), (F(2415, 16384), F(2415, 16384))),
        ((F(2415, 16384), F()), (F(), F())),
    ]
    for t in range(4):
        r = 3 - t
        votes = [tuple(parity(a & j) for j in J) for a in range(256)]
        chart = [transform(x) for x in votes]
        assert all(transform(a) == b for a, b in zip(chart, votes))
        quantities = [
            [1 - 2 * y if j.bit_count() == 4 else 0 for j, y in zip(J, x)]
            for x in votes
        ]
        hist = [Counter(), Counter()]
        net = [0, 0]
        fresh = [0, 0]
        changed = 0
        for a, b in product(range(256), repeat=2):
            c, d = quantities[a], quantities[b]
            means = sum(c), sum(d)
            gap = [v - w for v, w in zip(votes[a], votes[b])]
            ballots = [
                tuple(int(sum(gap[i :: 1 << r]) * (1 << r) < w) for i in range(1 << r))
                for w in (0, sum(gap))
            ]
            changed += ballots[0] != ballots[1]
            for center, ballot in enumerate(ballots):
                mask = (1 << r) - 1
                true = sum((c, d)[ballot[i & mask]][i] for i in range(8))
                matched = sum(means[ballot[i & mask]] for i in range(8))
                hist[center][true, matched] += 1
                net[center] += true
                fresh[center] += matched
                if b == ((a * 93 + 7) % 256):
                    assert ballot == tuple(
                        decide(i, r, chart[a], chart[b], center) for i in range(1 << r)
                    )
                    q = probes[:r], chart[a], chart[b], center
                    feedback = ask(q)
                    positions = [
                        site
                        for h, site in enumerate(loops)
                        if ((a, b)[feedback] >> h) & 1
                    ]
                    ans.append((t, a, b, center, feedback, positions, ballot, q))
        print("printed omitted bits", t, "changed", changed)
        for test in range(2):
            gain = F(-net[test], 8 * 65536)
            contrast = F(fresh[test], 64 * 65536) + gain
            assert sum(hist[test].values()) == 65536
            assert expected[t][test] == (gain, contrast)
            print(test, "gain", gain, "contrast", contrast)
        print(
            "best gain",
            min(hist[0]),
            "best contrast",
            max(w - 8 * v for v, w in hist[1]),
        )
    return ans


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    H = [r.copy() for r in late.H]
    H[0][1] ^= 32
    with patch.object(late, "H", H), patch.object(late, "PAD", old.PAD):
        program, w = late.circuit(400, source=lambda: data)
    n, rows = program.full()
    words = program.pair(w)
    del program
    perm, clean = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(clean), flush=True)
    names, C, B, index, J, loops, _, _, _, diff = get_tables(n, clean)
    chosen = signed_policy(J, index, B, C, loops)
    u, v = [late.relabel(i, perm) for i in words]
    assert late.satisfied(clean, u, v)
    true = old.restore(C)
    k = key.key(true, B)
    assert u ^ v == sum(1 << (i - 1) for i, e in diff.items() if e >> k & 1)
    invert = key.right_inverse(names, B)
    allcases = []
    for j in range(32):
        target = sum(((invert[i] >> j) & 1) << l for l, i in enumerate(names))
        new = flip(C, true ^ target)
        assert key.key(old.restore(new), B) == j
        allcases.append(sender(new))
    for t, a, b, m, y, positions, ballot, q in chosen:
        assert (
            parity((a, b)[y] & J[index[k]])
            == sum(((u ^ v) >> (i - 1)) & 1 for i in positions) % 2
        )
        for j, reply in enumerate(allcases):
            assert reply(q) == ballot[index[j] & ((1 << (3 - t)) - 1)]
    print(
        "actual placements",
        len(chosen),
        "verified old answers",
        len(chosen) * len(allcases),
    )


if __name__ == "__main__":
    ideal(8, 4, 4)
    if "--signed" in argv:
        signed()
