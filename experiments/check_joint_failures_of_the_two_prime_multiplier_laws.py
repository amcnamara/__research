"""Replay the scaled two-layer false covers and compare the clocks exactly."""

from collections import Counter
from itertools import product

import numpy as np
from coupled_demand_multipliers_with_correct_prime_laws import Arm, Coupling
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, certify, dot, units
from spurious_covers_from_certified_upper_multipliers import growth, witness


def clock():
    # Four upper positions. In the one padding block, each of the two
    # forbidden pairs is zero-zero. Reuse each complete 36864-index cycle.
    def arm(q):
        return Arm(Layer(q, 2, units(2), 2), (0, 0), (1, 1))

    law = Coupling(1, arm(3), arm(5))
    bits = (law.size - 1).bit_length() + 4
    whole, tail = divmod(2**bits, law.size)
    prior = (Counter(), Counter())
    after = (Counter(), Counter())
    good = old_good = 0

    def covers(pair):
        # On this control f is the inverse of the first multiplier.
        a, b = (evaluated[q][p] for q, p in zip((3, 5), pair, strict=True))
        return all(x or y for x, y in zip(a, b, strict=True))

    evaluated = {}
    for t in law.arms:
        q = t.upper.q
        nz = [t.upper.vector(i) for i in range(1, q**2)]
        evaluated[q] = {}
        for x in nz:
            f = next(z for z in nz if t.upper.mul(x, z) == t.z)
            for y in nz:
                evaluated[q][x, y] = t.upper.mul(y, f)
    for i in range(law.size):
        old = law.independent(i)
        new = law.bounded(i, bits)
        assert covers(new)
        if i < tail:
            assert law.bounded(i + whole * law.size, bits) == old
        for j in range(2):
            prior[j][old[j]] += whole + (i < tail)
            after[j][new[j]] += whole
            after[j][old[j]] += int(i < tail)
        old_good += (whole + (i < tail)) * covers(old)
        good += whole + int(i < tail and covers(old))
    assert after == prior
    assert {len(c) for c in prior} == {64, 576}
    assert all(sum(c.values()) == 2**bits for c in prior)
    assert 2**bits - tail <= good and good > old_good
    assert (whole, tail, old_good, good) == (28, 16384, 961190, 1047206)
    print("Clock", bits, "complete", whole, "tail", tail, "covers", old_good, good, flush=True)


def single(rows, q):
    """Exhaust all 11-digit messages on the 72 upper pad sites by bitsets."""
    assert len(rows) == 11 and all(len(row) == 72 for row in rows)

    def choices(r):
        w = np.array(list(product(range(q), repeat=len(r))), dtype=np.int16)
        return (w @ np.array(r, dtype=np.int16)) % q

    lo, hi = choices(rows[:5]), choices(rows[5:])
    bits = [
        [
            int.from_bytes(np.packbits(lo[:, j] != v, bitorder="little").tobytes(), "little")
            for v in range(q)
        ]
        for j in range(72)
    ]
    count = 0
    for vector in (-hi % q).tolist():
        rem = (1 << len(lo)) - 1
        for masks, v in zip(bits, vector, strict=True):
            rem &= masks[v]
            if not rem:
                break
        count += rem.bit_count()
    assert len(lo) * len(hi) == q**11
    return count


def scaled():
    # Two source, twelve pads of either kind. Both upper and lower
    # sections have three digits, with different upper pivot positions.
    D, m, d = 26, 7, 2
    P = units(m)

    def arm(q):
        ids = {3: (0, 1, 2), 5: (1, 2, 3)}[q]
        return Arm(
            Layer(q, D, tuple(P[i] for i in ids), 4),
            tuple(int(i not in ids) for i in range(m)),
            (1, 1, 1),
        )

    law = Coupling(d, arm(3), arm(5))
    assert law.banned == ((1, 0, 0, 0), (2, 1, 0, 0))
    # Index found using Random(25).randrange(M).
    index = (
        9932973198276329269867791194075696255803357676816707123056561020919621759200633610668382710
    )
    pair = law.at(index)
    bits = (law.size - 1).bit_length() + D * m
    assert law.bounded(index, bits) == tuple(h.multipliers for h in pair)
    for t, h in zip(law.arms, pair, strict=True):
        q = t.upper.q
        base = P[6:]
        lift = tuple(P[i] for i in range(6) if i not in t.sites)
        low = Layer(q, D, lift, 3)
        gen = [(0,) * (i * m) + base[0] + (0,) * ((D - 1 - i) * m) for i in range(D)]
        gen += low.generate([low.vector(1)] * D)
        gen += t.upper.generate(h.multipliers)[:10]  # three full and one partial coefficient
        gen.append(tuple(int(i >= d and (i < 14) == (q == 5)) for i in range(D) for _ in range(m)))
        checks = basis(q, gen, D * m)
        assert len(checks) == 136 and not any(dot(row, h.word) % q for row in checks)
        assert all(h.word[: d * m]) and all(map(any, h.evaluations))
        assert list(h.correction) == [{3: 1, 5: 2}[q], 0, 0]
        c = certify(q, checks, D, base, lift, t.upper.lifts, 3, 3)
        assert c and c[0] == 4
        where = [i * m + j for i in range(d, D) for j in t.sites]
        assert all(not any(row[j] for j in where) for row in gen[:-11])
        assert not single([[row[j] for j in where] for row in gen[-11:]], q)
        print(
            "Scaled",
            q,
            "support",
            c[0],
            "checks",
            len(checks),
            "correction",
            h.correction,
            "zeros",
            h.word.count(0),
            "unilateral successes 0 of",
            q**11,
            flush=True,
        )
    crt = tuple((10 * x + 6 * y) % 15 for x, y in zip(pair[0].word, pair[1].word, strict=True))
    assert all(crt) and crt[: d * m] == (1,) * (d * m)
    assert tuple(h.word.count(0) for h in pair) == (19, 16)
    assert all(60 <= 59 + w <= 73 for w in crt)


def constants():
    # Test the full-family degree slack and every old activation choice,
    # allowing either value independently at each clause position.
    for n in (4, 5, 8, 12):
        x = growth(n)
        assert dplus(x) and x.partial
        for mark, query in product(range(2), range(n)):
            assert all(witness(n, mark, query))
        print("Family", n, "d", x.d, "available complete coefficients", x.full)
    for q in (3, 5):
        # Envelope size and conditioning loss on one arm alone. With a
        # nonzero upper polynomial at least 97% of all positions are
        # independent test sites in padding before the nonzero puncture.
        assert 2 ** (3 + 2700) * q**101 * (q - 1) ** 9700 < q**9700


def dplus(x):
    return x.d + 1 <= x.full and 99 * (255 * 100 - 256) > 97 * 256 * 100


if __name__ == "__main__":
    constants()
    scaled()
    clock()
