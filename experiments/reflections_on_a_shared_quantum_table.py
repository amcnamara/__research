"""Exact common-table decision, fully adaptive reads, and Walsh controls."""

from fractions import Fraction
from itertools import product
from random import Random


def adaptive_decision(stages, read):
    address = 0
    value = read(address)
    for j in range(stages):
        sibling = read(address | (1 << j))
        address |= (value ^ sibling) << j
        value = sibling
    return value


def reflected_probability(stages, table):
    """Apply the signed rank-one reflection and the phase parity gate exactly."""
    size = 1 << (stages + 4)
    assert len(table) == size
    signs = [1 - 2 * entry for entry in table]
    amplitude = [1] + [0] * (size - 1)
    for j in range(stages):
        signed_sum = sum(a * h for a, h in zip(amplitude, signs))
        spread = [size * a - 2 * h * signed_sum for a, h in zip(amplitude, signs)]
        bit = 1 << j
        for i in range(size):
            if not i & bit:
                k = i | bit
                plus = signs[i] * (spread[i] + spread[k])
                minus = signs[k] * (spread[i] - spread[k])
                amplitude[i] = plus + minus
                amplitude[k] = plus - minus
    denominator = (2 * size) ** (2 * stages)
    assert sum(a * a for a in amplitude) == denominator
    return Fraction(sum(a * a for a, b in zip(amplitude, table) if b), denominator)


def walsh(vector):
    width = 1
    out = list(vector)
    while width < len(out):
        for start in range(0, len(out), 2 * width):
            for i in range(start, start + width):
                a, b = out[i], out[i + width]
                out[i], out[i + width] = a + b, a - b
        width *= 2
    return out


def full_mix_probability(width, table):
    size = 1 << width
    assert len(table) == size
    amplitude = [1] * size
    for _ in range(width):
        amplitude = walsh([a * (1 - 2 * b) for a, b in zip(amplitude, table)])
    denominator = size ** (width + 1)
    assert sum(a * a for a in amplitude) == denominator
    return Fraction(sum(a * a for a, b in zip(amplitude, table) if b), denominator)


def projected_table(stages, word):
    table = [0] * (1 << (stages + 4))
    for j, address in enumerate([0] + [1 << i for i in range(stages)]):
        table[address] = word >> j & 1
    return table


def exact_degree(values):
    coefficients = list(values)
    for j in range((len(values) - 1).bit_length()):
        bit = 1 << j
        for mask in range(len(values)):
            if mask & bit:
                coefficients[mask] -= coefficients[mask ^ bit]
    return max(i.bit_count() for i, value in enumerate(coefficients) if value)


def check():
    counts = []
    for width in (1, 2, 3):
        probabilities = [
            full_mix_probability(width, table)
            for table in product((0, 1), repeat=1 << width)
        ]
        counts.append((
            sum(Fraction(1, 3) < p < Fraction(2, 3) for p in probabilities),
            probabilities.count(Fraction(1, 2)),
        ))
    assert counts == [(0, 0), (6, 6), (34, 0)]
    assert full_mix_probability(2, [0, 0, 1, 1]) == Fraction(1, 2)
    assert full_mix_probability(3, [0] * 5 + [1] * 3) == Fraction(27, 64)
    print("Full-mix forbidden counts and exact midpoints:", counts)

    rng = Random(915001)
    dense_checks = restriction_checks = 0
    largest_error = Fraction()
    for stages in range(1, 9):
        size = 1 << (stages + 4)
        bound = Fraction(4 * stages * stages, size)
        assert bound <= Fraction(9, 32)
        restricted = []
        for word in range(1 << (stages + 1)):
            table = projected_table(stages, word)
            bit = adaptive_decision(stages, table.__getitem__)
            prefix = word % (1 << stages)
            assert bit == ((word >> stages) and prefix in (0, (1 << stages) - 1))
            restricted.append(bit)
            if stages <= 4:
                probability = reflected_probability(stages, table)
                assert abs(bit - probability) <= bound
                dense_checks += 1
            restriction_checks += 1
        if stages >= 2:
            sensitive = 1 << stages
            assert restricted[sensitive] and all(
                not restricted[sensitive ^ (1 << j)] for j in range(stages + 1)
            )
            assert exact_degree(restricted) == stages + int(stages % 2 == 0)
        for _ in range(20):
            table = [rng.randrange(2) for _ in range(size)]
            bit = adaptive_decision(stages, table.__getitem__)
            probability = reflected_probability(stages, table)
            largest_error = max(largest_error, abs(probability - bit))
            assert abs(probability - bit) <= bound
            dense_checks += 1
    assert largest_error > 0
    print("Genuine restricted decisions:", restriction_checks)
    print("Exact reflected probabilities:", dense_checks, "largest observed error", float(largest_error))

    stages = 96
    queries = []

    def actual_read(address):
        assert 0 <= address < (1 << (stages + 4))
        queries.append(address)
        return ((address * 0x9E3779B97F4A7C15) ^ (address >> 7)).bit_count() & 1

    result = adaptive_decision(stages, actual_read)
    assert len(set(queries)) == len(queries) == 97
    print("100-bit address execution:", len(queries), "actual reads, decision", result)


if __name__ == "__main__":
    check()
