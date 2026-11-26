"""Enumerate parallel coset unions on four bits and check reciprocal moments."""
from itertools import combinations

N = 4
POLE = 1 << N
MODULUS = 0b100101  # X^5 + X^2 + 1


def multiply(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 32:
            a ^= MODULUS
    return product


def power(a, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, a)
        a = multiply(a, a)
        exponent >>= 1
    return result


def span_extensions():
    spaces = {frozenset({0})}
    frontier = list(spaces)
    while frontier:
        space = frontier.pop()
        for v in range(1 << N):
            if v in space:
                continue
            extension = space | {v ^ x for x in space}
            if extension not in spaces:
                spaces.add(extension)
                frontier.append(extension)
    return spaces


def moments(points, order=5):
    out = [0 for _ in range(1, order + 1, 2)]
    for x in points:
        weight = power(POLE ^ x, 30)
        assert multiply(weight, POLE ^ x) == 1
        for j in range(len(out)):
            out[j] ^= power(weight, 2 * j + 1)
    return out


def product_weight(x, shift=0):
    polynomial = 1
    for i in range(N):
        if x & (1 << i):
            polynomial ^= polynomial << (shift + i + 1)
    return polynomial


def product_checks(points, max_degree, shift=0):
    for mask in range(1 << N):
        if mask.bit_count() > max_degree:
            continue
        total = 0
        for x in points:
            if x & mask == mask:
                total ^= product_weight(x, shift)
        if total:
            return True
    return False


def check_parity_blocks():
    # Two blocks represent all sixteen possible truth tables on two variables.
    for shift in (0, 37):
        weights = []
        for offset in (0, 4):
            powers = [1 ^ (1 << (shift + offset + i)) for i in range(1, 5)]
            def pair_sum(left, right):
                product = left
                product ^= left << (right.bit_length() - 1)
                return left ^ right ^ product
            first = pair_sum(powers[0], powers[3])
            second = pair_sum(powers[1], powers[2])
            assert first and first == second
            weights.append((first, second))
        for table in range(16):
            total = 0
            for assignment in range(4):
                if table & (1 << assignment):
                    left = weights[0][assignment & 1]
                    right = weights[1][assignment >> 1]
                    total ^= left ^ (left << (right.bit_length() - 1))
            assert bool(total) == bool(table.bit_count() % 2)


def main():
    check_parity_blocks()
    checks = [0] * 6
    first_missing = {}
    for space in sorted(span_extensions(), key=lambda s: (len(s), sorted(s))):
        cosets = sorted({tuple(sorted(v ^ x for x in space))
                         for v in range(1 << N)})
        for r in range(1, min(5, len(cosets)) + 1):
            for choice in combinations(cosets, r):
                union = sorted(x for coset in choice for x in coset)
                values = moments(union, r)
                assert any(values), (space, choice)
                assert product_checks(union, r.bit_length() - 1)
                assert product_checks(union, 0, N * (N + 1) // 2 + 1)
                if r % 2 or r == 2:
                    assert product_checks(union, 0)
                checks[r] += 1
                if r > 1 and not any(values[:-1]):
                    first_missing.setdefault(r, (union, values))
    print("Coset unions checked by representation count", checks[1:])
    print("First sets requiring the last moment", first_missing)


if __name__ == "__main__":
    main()
