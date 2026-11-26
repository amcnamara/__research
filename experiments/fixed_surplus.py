"""Compare the canonical first-occurrence determinant formula to cube sums."""

from itertools import combinations, product
from random import Random


def multiply(a, b, modulus):
    result = 0
    field_order = 1 << (modulus.bit_length() - 1)
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & field_order:
            a ^= modulus
    return result


def determinant(matrix, modulus):
    n = len(matrix)
    order = 1 << (modulus.bit_length() - 1)
    value = 1
    for col in range(n):
        pivot = next((i for i in range(col, n) if matrix[i][col]), None)
        if pivot is None:
            return 0
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        diagonal = matrix[col][col]
        value = multiply(value, diagonal, modulus)
        inverse = next(x for x in range(1, order) if multiply(diagonal, x, modulus) == 1)
        for row in range(col + 1, n):
            scale = multiply(matrix[row][col], inverse, modulus)
            for j in range(col, n):
                matrix[row][j] ^= multiply(scale, matrix[col][j], modulus)
    return value


def marked_sum(forms, variables, modulus):
    count = len(forms)
    surplus = count - variables
    if surplus < 0:
        return 0
    result = 0
    for marks in combinations(range(count), surplus):
        remaining = [i for i in range(count) if i not in marks]
        for labels in product(range(variables + 1), repeat=surplus):
            earliest = [count] * (variables + 1)
            factor = 1
            for i, label in zip(marks, labels):
                factor = multiply(factor, forms[i][label], modulus)
                earliest[label] = min(earliest[label], i)
            if factor:
                matrix = [
                    [forms[i][j] if i < earliest[j] else 0 for j in range(1, variables + 1)]
                    for i in remaining
                ]
                result ^= multiply(factor, determinant(matrix, modulus), modulus)
    return result


def cube_sum(forms, variables, modulus):
    result = 0
    for point in product((0, 1), repeat=variables):
        value = 1
        for constant, *coefficients in forms:
            local = constant
            for bit, coefficient in zip(point, coefficients):
                if bit:
                    local ^= coefficient
            value = multiply(value, local, modulus)
        result ^= value
    return result


def main():
    checked = 0
    for variables, count in ((0, 0), (0, 2), (1, 3), (2, 3), (2, 4), (3, 2)):
        possible = list(product((0, 1), repeat=variables + 1))
        for forms in product(possible, repeat=count):
            assert marked_sum(forms, variables, 0b11) == cube_sum(forms, variables, 0b11)
            checked += 1
    print(f'{checked} exhaustive binary coefficient arrays passed')

    rng = Random(91723)
    checked = 0
    for variables in range(6):
        for count in range(max(0, variables - 1), variables + 4):
            for _ in range(9):
                forms = [
                    [rng.randrange(8) for _ in range(variables + 1)]
                    for _ in range(count)
                ]
                assert marked_sum(forms, variables, 0b1011) == cube_sum(forms, variables, 0b1011)
                checked += 1
    print(f'{checked} seeded field-of-eight coefficient arrays passed')


if __name__ == '__main__':
    main()
