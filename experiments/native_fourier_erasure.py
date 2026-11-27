"""Integer Walsh and Pauli contractions for the signed NAE erasure calculation."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def character(left, right):
    return (-1) ** ((left & right).bit_count() % 2)


def relative(word, triples):
    output = 0
    for index, (first, second, third) in enumerate(triples):
        for offset, other in enumerate((second, third)):
            parity = ((word >> first) ^ (word >> other)) & 1
            output |= parity << (2 * index + offset)
    return output


def components(packed, size):
    return tuple((packed >> (2 * i)) & 3 for i in range(size))


def square(gaussian_integer):
    return int(gaussian_integer.real) ** 2 + int(gaussian_integer.imag) ** 2


def controls(tables):
    triples = ((0, 1, 2), (1, 3, 2), (0, 2, 3))[:len(tables)]
    words = range(16)
    records = range(4 ** len(tables))
    encoding = [relative(x, triples) for x in words]
    digits = [components(z, len(tables)) for z in records]
    transform = [
        [sum(character(u, y) * table[y] for y in range(4)) for u in range(4)]
        for table in tables
    ]
    fourier = [prod(f[u] for f, u in zip(transform, digits[k])) for k in records]
    joint = [[prod(f[y] for f, y in zip(tables, digits[z ^ encoding[x]]))
              for x in words] for z in records]
    norm = 16 * prod(sum(map(square, table)) for table in tables)
    assert sum(square(v) for row in joint for v in row) == norm

    for z, x in product(records, words):
        amplitude = sum(a * character(k, z ^ encoding[x]) for k, a in enumerate(fourier))
        assert amplitude == len(records) * joint[z][x]

    code = set(encoding)
    different = [min(sum(bool(s) for s in digits[z ^ c]) for c in code) for z in records]
    truth_weights = [prod(square(f[v]) for f, v in zip(tables, row)) for row in digits]
    for radius in range(len(tables) + 1):
        measured = sum(square(v) for z, row in enumerate(joint) if different[z] <= radius
                       for v in row)
        independent = 16 * sum(w for z, w in enumerate(truth_weights) if different[z] <= radius)
        assert measured == independent
        ball = sum(sum(bool(y) for y in row) <= radius for row in digits)
        assert measured <= 16 * len(code) * ball * max(truth_weights)
    if all(0 in table for table in tables):
        satisfying = sum(truth_weights[encoding[x]] > 0 for x in words)
        assert Fraction(sum(truth_weights[z] for z in code), sum(truth_weights)) == Fraction(
            satisfying * len(code), 16 * 3 ** len(tables))

    def dense_moment(z, translation, sign):
        phase = 1j ** ((translation & sign).bit_count() % 2)
        return sum(phase * character(sign, x) * joint[z][x] * joint[z][x ^ translation].conjugate()
                   for x in words)

    def factor_moment(mask, translation, sign):
        if any(character(mask, encoding[x]) != character(sign, x) for x in words):
            return 0
        value = 16 * 1j ** ((translation & sign).bit_count() % 2)
        for table, u, shift in zip(tables, digits[mask], digits[encoding[translation]]):
            value *= sum(character(u, y) * table[y] * table[y ^ shift].conjugate()
                         for y in range(4))
        return value

    moments = 0
    for translation, sign in product(words, words):
        dense = [dense_moment(z, translation, sign) for z in records]
        for mask in records:
            assert sum(character(mask, z) * v for z, v in enumerate(dense)) == factor_moment(
                mask, translation, sign)
            moments += 1

    targets = [(3 * z + 1 & 15, z.bit_count() & 15) for z in records]
    adaptive = sum(dense_moment(z, *targets[z]) for z in records)
    estimator = 0
    for z, x in product(records, words):
        a, b = targets[z]
        phase = 1j ** ((a & b).bit_count() % 2) * character(b, x)
        v, partner = joint[z][x], joint[z][x ^ a]
        if v:
            sample = Fraction(2 * int((phase * v * partner.conjugate()).real),
                              square(v) + square(partner))
            assert abs(sample) <= 1
            estimator += square(v) * sample
    assert adaptive.imag == 0 and estimator == int(adaptive.real)

    # Each pair of distinct nonzero binary rows is linearly independent.
    cells = 0
    record_weights = [sum(map(square, row)) for row in joint]
    for a, b in combinations(records[1:], 2):
        for first, second in product((1, -1), repeat=2):
            mass = sum(record_weights[z] for z in records
                       if character(z, a) == first and character(z, b) == second)
            assert 9 * mass <= 4 * norm
            dense = sum(dense_moment(z, 3, 1) for z in records
                        if character(z, a) == first and character(z, b) == second)
            expansion = (factor_moment(0, 3, 1) + first * factor_moment(a, 3, 1)
                         + second * factor_moment(b, 3, 1)
                         + first * second * factor_moment(a ^ b, 3, 1))
            assert expansion == 4 * dense
            cells += 1

    # An affine correction on the first three source sites, with a dense record parity.
    rows = (len(records) - 1, 1, 6)
    def shift(z):
        return sum(((z & mask).bit_count() % 2) << bit for bit, mask in enumerate(rows))
    base_image = {(x ^ shift(encoding[x])) & 7 for x in words}
    for error in records:
        counts = [0] * 8
        for x in words:
            counts[(x ^ shift(encoding[x] ^ error)) & 7] += 1
        assert set(counts) <= {0, 16 // len(base_image)}
        assert {i for i, count in enumerate(counts) if count} == {v ^ shift(error) for v in base_image}
    return 16 * len(records), moments, cells, len(records)


def main():
    cases = [
        [(0, 1, 1j, -1), (1j, -1j, 0, 1)],
        [(1, 2, -2j, -2), (2j, -1, 2, 2j)],
        [(0, 1, 1, 1), (1j, 0, -1, 1), (1, 1j, 1, 0)],
    ]
    counts = list(map(controls, cases))
    print("joint amplitudes, Pauli characters, affine cell controls, uniform slices:",
          *map(sum, zip(*counts)))


if __name__ == "__main__":
    main()
