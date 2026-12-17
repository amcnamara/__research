"""One post-coefficient answer from an earlier summary of the old input.

Use the unmodified signed eight-root control. Integrate over both the
balanced-mask choice and the dyadic smoothed decision, including its
unused slots. The earlier local solver for these clauses is explicit.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt
from random import Random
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

CHOICE = 1 << 22
SLOTS = 1 << 32


def smooth(width):
    # Rational truncation. Replace 1/sqrt(width) and pi by fixed
    # rational constants at much higher precision than the reply coin.
    def atan(x):
        return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(48))

    pi = 16 * atan(F(1, 5)) - 4 * atan(F(1, 239))
    c = F(isqrt((1 << 192) // width), 1 << 96)
    y = {}
    for turn in range(-width, width + 1):
        x = 4 * c * turn
        s = sum(
            (-1) ** j
            * x ** (2 * j + 1)
            / (factorial(2 * j + 1) * (2 * j + 1) * (2 * j + 2))
            for j in range(32)
        )
        assert -pi <= 2 * s <= pi
        y[turn] = round(CHOICE * (F(1, 2) - s / pi))
    assert all(v + y[-j] == CHOICE for j, v in y.items())
    return y


def retain(C, queries):
    x = old.restore(C)
    return sum(parity(v & x) << i for i, v in enumerate(queries))


def compare(labels, probes, keys, physical):
    signs = {
        a: tuple(1 - 2 * parity(a & x) for x in labels)
        for a in range(256)
        if a.bit_count() == 4
    }
    pairs = [(a, b) for a, b in product(signs, repeat=2) if a ^ b in signs]
    assert len(pairs) == 2520
    repetitions = SLOTS // len(pairs)
    print("remainder", SLOTS - len(pairs) * repetitions)
    for size in (1, 2, 4, 8):
        B = 8 // size
        nb = B.bit_length() - 1
        old_state = [retain(C, probes[:nb]) for C in keys]
        assert Counter(old_state) == {i: 32 // B for i in range(B)}
        votes = smooth(size)
        print("width", size, "first-report slots", list(votes.values()))
        net = [0] * 8
        shifted = [0] * 8
        hist = Counter()
        exact = [0] * 8
        replay = 0
        for a, b in pairs:
            A = signs[a]
            C = signs[b]
            # Entire old side retained state is the index, not the word.
            # The leaves in this vector are computed by the receiver.
            options = []
            for i in range(B):
                z = (sum(A[i::B]) - sum(C[i::B])) // 2
                hit = votes[z]
                options.append(hit)
                hist[z] += 1
                for j in range(i, 8, B):
                    net[j] += hit * A[j] + (CHOICE - hit) * C[j]
                    shifted[j] += hit * sum(A) + (CHOICE - hit) * sum(C)
                    exact[j] += A[j] if z < 0 else C[j] if z > 0 else (A[j] + C[j]) // 2
            # The reply for a fixed coin consists of one bit. Verify its
            # two boundary slots on each of the 32 genuine old variants.
            for ordinal, i in enumerate(old_state):
                for coin in [options[i] - 1, options[i]]:
                    assert 0 <= coin < CHOICE
                    message = sum(
                        int(coin >= cut) << j for j, cut in enumerate(options)
                    )
                    response = (message >> i) & 1
                    selected = (a, b)[response]
                    assert (
                        1
                        - 2 * (sum((selected >> j) & 1 for j in physical[ordinal]) % 2)
                        == (A if coin < options[i] else C)[ordinal % 8]
                    )
                    replay += 1
        actual = [F(repetitions * v, CHOICE * SLOTS) for v in net]
        fresh = [F(repetitions * v, 8 * CHOICE * SLOTS) for v in shifted]
        gain = -sum(actual) / 8
        gap = gain + sum(fresh) / 8
        print("integer sums", net, shifted)
        print(
            "gain and contrast",
            gain,
            gap,
            "unrounded hard gain",
            F(-sum(exact), 8 * len(pairs)),
            "per bin",
            hist,
        )
        assert replay == 161280
        assert all(v < 0 for v in actual)
        expected = {
            8: (F(672143647149, 2199023255552), F(23810800504413, 70368744177664)),
            4: (F(3251796082041, 17592186044416), F(3419995811349, 17592186044416)),
            2: (F(14144758278183, 140737488355328), F(44417269425633, 562949953421312)),
            1: (F(2074417576933, 35184372088832), F()),
        }
        assert expected[B] == (gain, gap)
        if B == 1:
            assert gap == 0
        else:
            assert gap > 0
        # Independent sign reference before the outer overflow coin.
        risk = sum(
            comb(2 * size, z + size) * z * (CHOICE - 2 * v) for z, v in votes.items()
        )
        U = F(risk, 4**size * CHOICE * size)
        print("ideal", U, "hard ideal", F(comb(2 * size, size), 4**size))
        assert U > 0


def main():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        printer, true = late.circuit(400, source=lambda: data)
    n, rows = printer.full()
    pair = printer.pair(true)
    del printer
    perm, received = late.rename(n, rows, Random(847))
    del rows
    names, C, B, index, labels, loops, _, _, _, diff = get_tables(n, received)
    probes = [
        row(
            B,
            next(
                q
                for q in range(1, 32)
                if all(parity(i & q) == index[i] >> t & 1 for i in range(32))
            ),
        )
        for t in range(3)
    ]
    inv = key.right_inverse(names, B)
    base = old.restore(C)
    keys = []
    for i in range(8):
        for j in range(32):
            if index[j] != i:
                continue
            target = sum(((inv[u] >> j) & 1) << h for h, u in enumerate(names))
            new = flip(C, target ^ base)
            assert key.key(old.restore(new), B) == j
            keys.append((i, new))
    keys.sort(key=lambda z: z[0])
    variants = [keys[4 * i + j][1] for j in range(4) for i in range(8)]
    assert [retain(C, probes) for C in variants] == list(range(8)) * 4
    physical = [
        [
            j
            for j, site in enumerate(loops)
            if (diff[site] >> key.key(old.restore(U), B)) & 1
        ]
        for U in variants
    ]
    compare(labels, probes, variants, physical)
    a, b = [late.relabel(v, perm) for v in pair]
    assert late.satisfied(received, a, b)
    assert (
        sum(((a ^ b) >> (i - 1) & 1) << j for j, i in enumerate(loops))
        == labels[retain(C, probes)]
    )
    for m in range(256):
        assert sum(
            ((a ^ b) >> (u - 1) & 1) for j, u in enumerate(loops) if m >> j & 1
        ) % 2 == parity(m & labels[retain(C, probes)])
    print("physical", n, len(received), retain(C, probes), len(loops))


if __name__ == "__main__":
    main()
