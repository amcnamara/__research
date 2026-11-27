"""Exact controls for random restrictions of the signed NAE Fourier cycle sum."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


def failure(values):
    return int(len(set(values)) == 1)


def sign(bit):
    return (-1) ** (bit % 2)


def independent_mask_weight(mask, count, rate):
    size = mask.bit_count()
    return rate**size * (1 - rate) ** (count - size)


def cycle_checks():
    # Each pair of entries encodes a two-bit relative-word test and its forbidden value.
    tests = [((0, 1, 2), 0), ((0, 1, 3), 2), ((2, 1, 3), 1)]
    n = 4
    count = len(tests)
    words = range(1 << n)
    masks = range(1 << count)
    failures = []
    for word in words:
        failed = 0
        for index, ((i, j, k), forbidden) in enumerate(tests):
            first = ((word >> i) ^ (word >> j)) & 1
            second = ((word >> i) ^ (word >> k)) & 1
            if first + 2 * second == forbidden:
                failed |= 1 << index
        failures.append(failed)

    sums = [[0] * len(words) for _ in masks]
    labels = []
    for packets in product(range(4), repeat=count):
        syndrome = 0
        linear = 0
        support = 0
        for index, (((i, j, k), forbidden), u) in enumerate(zip(tests, packets)):
            if u & 1:
                syndrome ^= (1 << i) | (1 << j)
            if u & 2:
                syndrome ^= (1 << i) | (1 << k)
            if u:
                support |= 1 << index
            linear += (forbidden & u).bit_count()
        phase = sign(linear + support.bit_count())
        labels.append((syndrome, phase, support))
        for mask in masks:
            if support & ~mask == 0:
                sums[mask][syndrome] += phase

    for mask, gauss in enumerate(sums):
        scale = 1 << mask.bit_count()
        assert sum(value**2 for value in gauss) == scale**2
        for word in words:
            walsh = sum(value * sign((word & b).bit_count()) for b, value in enumerate(gauss))
            assert walsh == scale * sign((failures[word] & mask).bit_count())
    for temperature in [Fraction(0), Fraction(1, 3), Fraction(3, 4)]:
        t = (1 - temperature) / (3 + temperature)
        p = (1 - temperature) / 2
        weighted = [Fraction(0)] * len(words)
        for syndrome, phase, support in labels:
            weighted[syndrome] += phase * t ** support.bit_count()
        for syndrome, value in enumerate(weighted):
            assert value == sum(
                independent_mask_weight(mask, count, t) * sums[mask][syndrome]
                for mask in masks
            )
        target = [entry / (1 + t) ** count for entry in weighted]
        target_norm = sum(entry**2 for entry in target)
        assert target_norm == sum(temperature ** (2 * word.bit_count()) for word in failures) / len(words)
        error = sum(
            independent_mask_weight(mask, count, p)
            * sum((Fraction(sums[mask][b], 1 << mask.bit_count()) - target[b]) ** 2 for b in words)
            for mask in masks
        )
        assert error == 1 - target_norm
    return len(words) * len(masks)


@cache
def guard_transfer(literals, reference, last_reference=None, temperature=Fraction(0)):
    # Direct evaluation retains h3 in both ternaries where the compiler places it.
    d1, d2, d3, d4, d5, d6 = literals
    if last_reference is None:
        last_reference = reference
    passes = partial_passes = signed_partial = 0
    for h1, h2, h3, s1, s2, s3, s4 in product(range(2), repeat=7):
        raw = []
        ternaries = [(d1, d2, h1), (1 - h1, d3, h2), (1 - h2, d4, h3), (1 - h3, d5, d6)]
        references = [reference, reference, reference, last_reference]
        for (a, b, c), s, r in zip(ternaries, [s1, s2, s3, s4], references):
            raw.extend([failure((a, b, s)), failure((1 - s, c, r))])
        passes += temperature ** sum(raw)
        partial_weight = temperature ** sum(raw[:5])
        partial_passes += partial_weight
        signed_partial += partial_weight * sign(sum(raw[6:]))
    return tuple(Fraction(value, 128) for value in (passes, partial_passes, signed_partial))


def native_context_checks():
    cases = 0
    for reference, old_literals, square, forbidden_parity in product(
        range(2), product(range(2), repeat=3), product(range(2), repeat=3), range(2)
    ):
        factors = []
        for row in product(range(2), repeat=3):
            if sum(row) % 2 == forbidden_parity:
                square_literals = tuple(a ^ b for a, b in zip(square, row))
                factors.append(guard_transfer(old_literals + square_literals, reference))
        full, partial, signed_event = (prod(column) for column in zip(*factors))
        assert partial >= full
        assert signed_event == -partial / 16
        twisted = full - 2 * signed_event / (1 << 12)
        assert twisted == full + partial / (1 << 15)
        assert twisted >= (1 + Fraction(1, 1 << 15)) * full
        cases += 1

    for left, right, helper in product(range(2), repeat=3):
        bits = (failure((left, 1 - right, helper)), failure((left, 1 - right, 1 - helper)))
        mean_phase = Fraction(sum(sign(i * bits[0] + j * bits[1]) for i, j in product(range(2), repeat=2)), 4)
        assert mean_phase == int(left == right)
    for left, right, selected in product(range(2), repeat=3):
        singleton = sum(
            sign(failure((left, 1 - right, helper ^ selected))) for helper in range(2)
        )
        assert singleton == 2 * int(left == right)
    return cases


def cold_reference_checks():
    temperature = Fraction(1, 16)
    rows = [row for row in product(range(2), repeat=3) if sum(row) % 2 == 1]
    for square, quartet in product(product(range(2), repeat=3), product(range(2), repeat=4)):
        factors = []
        negatives = 0
        selected_refs = []
        for row, r in zip(rows, quartet):
            literals = (0, 1, 0) + tuple(a ^ b for a, b in zip(square, row))
            factors.append(guard_transfer(literals, 0, r, temperature))
            negatives += literals[-1] == literals[-2] == r
            if literals[-1] == literals[-2]:
                selected_refs.append(r)
        full, partial, signed_event = (prod(column) for column in zip(*factors))
        assert full <= partial <= full * temperature ** -12
        assert signed_event == sign(negatives) * partial / 16
        assert len(selected_refs) == 2
        assert signed_event == -sign(sum(selected_refs)) * partial / 16
        if len(set(quartet)) == 1:
            assert signed_event < 0

    # On the four-cycle h=1. Exhaust all site fields of oscillation zero or one.
    patterns = tuple(product(range(2), repeat=4))
    ratio = 4 * temperature**2  # Delta=2, J=3
    for fields in product((None, 0, 1), repeat=4):
        masses = []
        for word in patterns:
            edge_cost = 3 * sum(word[i] != word[(i + 1) % 4] for i in range(4))
            site_cost = sum(r is not None and r != bit for r, bit in zip(fields, word))
            masses.append(temperature ** (edge_cost + site_cost))
        for site in range(4):
            minor_mass = sum(
                weight for word, weight in zip(patterns, masses) if word[site] != int(sum(word) > 2)
            )
            assert minor_mass / sum(masses) <= ratio / (1 - ratio)


def attachment_checks():
    for anchor, mask in product(range(2), range(8)):
        total = 0
        for first, second in product(range(2), repeat=2):
            failed = [
                failure((anchor, first ^ (pattern & 1), second ^ (pattern >> 1)))
                for pattern in range(3)
            ]
            total += sign(sum(bit for i, bit in enumerate(failed) if mask & (1 << i)))
        assert Fraction(total, 4) == 1 - Fraction(mask.bit_count(), 2)
    for temperature in [Fraction(0), Fraction(1, 4), Fraction(2, 3)]:
        p = (1 - temperature) / 2
        terms = [
            independent_mask_weight(mask, 3, p) * (1 - Fraction(mask.bit_count(), 2))
            for mask in range(8)
        ]
        assert sum(terms) == 1 - 3 * p / 2
        assert sum(map(abs, terms)) == sum(terms) + p**3


if __name__ == "__main__":
    walsh_cases = cycle_checks()
    contexts = native_context_checks()
    cold_reference_checks()
    attachment_checks()
    print(f"Verified {walsh_cases} mask-word Walsh values and 3 exact optimal vector variances.")
    print(f"Verified the signed transfer and multiplicative gain on {contexts} complete square contexts.")
    print("Verified 128 positive-temperature context signs and 324 finite reference minority bounds.")
    print("Verified all 8 synchronization words and 16 anchored mask transfers at 3 temperatures.")
