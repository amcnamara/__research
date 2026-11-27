"""Replay chunked scalar synthesis and explicitly priced Frobenius inversion."""

from random import Random

from field_quotient_equivalence import dot, pow_field


def chunk_polynomial(coefficients, alpha, modulus, block, chunk):
    powers = [1]
    for _ in range(block):
        powers.append(dot(powers[-1], alpha, modulus))
    tables = []
    for i in range(0, block, chunk):
        table = [0]
        for v in powers[i:min(block, i+chunk)]:
            table += [x ^ v for x in table]
        tables.append(table)
    result = 0
    for left in reversed(range(0, max(1, coefficients.bit_length()), block)):
        value = 0
        for j, table in enumerate(tables):
            value ^= table[(coefficients >> (left+j*chunk)) & (len(table)-1)]
        result = dot(result, powers[-1], modulus) ^ value
    return result


def frobenius_inverse(alpha, k, modulus):
    index = 1
    value = alpha
    cost = 0
    for bit in bin(k-1)[3:]:
        value = dot(pow_field(value, 1 << index, modulus), value, modulus)
        cost += index
        index *= 2
        if bit == '1':
            value = dot(dot(value, value, modulus), alpha, modulus)
            index += 1
            cost += 1
    assert index == k-1 and cost+1 == k-1
    return dot(value, value, modulus)


if __name__ == '__main__':
    rng = Random(3701)
    evaluations = inverses = 0
    for k, modulus in [(2, 7), (3, 11), (4, 19), (5, 37), (6, 67), (7, 131), (8, 283)]:
        for alpha in range(1, 1 << k):
            inverse = frobenius_inverse(alpha, k, modulus)
            assert dot(alpha, inverse, modulus) == 1
            inverses += 1
            for block, chunk in [(5, 2), (7, 3), (11, 4)]:
                coefficient = rng.getrandbits(47)
                direct = 0
                for i in reversed(range(coefficient.bit_length())):
                    direct = dot(direct, alpha, modulus) ^ (coefficient >> i & 1)
                assert chunk_polynomial(coefficient, alpha, modulus, block, chunk) == direct
                evaluations += 1
    print(evaluations, 'blocked scalar evaluations;', inverses, 'Frobenius inversions with exact shift cost')
