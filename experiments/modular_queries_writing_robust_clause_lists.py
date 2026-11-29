"""Linear-size modular input codes and a masked polynomial test for input parity."""

from math import isqrt

from coded_inputs_for_the_physical_gap import evaluation_powers, extension_tables, polynomial_remainder


def inner_functionals(elements, p):
    """Deterministically separate every nonzero symbol on at least a quarter of the rows."""
    degree = len(elements[0])
    length = 16 * (degree + 1) * (p - 1).bit_length()
    if len(elements) <= length:
        return elements
    nonzero = elements[1:]
    zeros = [tuple(j for j, value in enumerate(nonzero)
                   if sum(a * b for a, b in zip(row, value)) % p == 0)
             for row in elements]
    weight = [1] * len(nonzero)
    selected = []
    for _ in range(length):
        index = min(range(len(elements)), key=lambda i: sum(weight[j] for j in zeros[i]))
        selected.append(elements[index])
        for j in zeros[index]:
            weight[j] *= 2
    return selected


def compact_modular_forms(p, n):
    """Return the scalar query masks before one-hot encoding the answers."""
    elements, modulus = extension_tables(p, n, packed=True)
    degree = len(modulus) - 1
    terms = (n + degree - 1) // degree
    rows = inner_functionals(elements, p)
    for point in elements:
        columns = []
        for value in evaluation_powers(point, terms, modulus, p):
            for j in range(min(degree, n - len(columns))):
                columns.append(polynomial_remainder((0,) * j + value, modulus, p))
        for row in rows:
            yield tuple(sum(a * b for a, b in zip(v, row)) % p for v in columns)


def centered_parity_polynomial(p, n):
    """Binomial-basis coefficients for unwrapping weight in a central period."""
    if n < 1 or p < 3 or p % 2 == 0 or any(p % i == 0 for i in range(3, isqrt(p) + 1, 2)):
        raise ValueError("a positive length and odd prime are required")
    period = p
    while (period - 1) ** 2 < 4 * n:
        period *= p
    start = (n - period + 1) // 2
    differences = [(start + (r - start) % period) % 2 for r in range(period)]
    coefficients = []
    while differences and len(coefficients) <= n:
        coefficients.append(differences[0])
        differences = [(b - a) % p for a, b in zip(differences, differences[1:])]
    return period, tuple(coefficients)


def evaluate_masked_parity(p, word, mask, coefficients):
    """Evaluate the actual multilinear polynomial by elementary symmetric sums."""
    elementary = [1] + [0] * (len(coefficients) - 1)
    adjustment = 0
    for value, flip in zip(word, mask, strict=True):
        if value not in (0, 1) or flip not in (0, 1):
            raise ValueError("the message and mask must be Boolean")
        adjustment ^= flip
        if value ^ flip:
            for i in range(len(elementary) - 1, 0, -1):
                elementary[i] = (elementary[i] + elementary[i-1]) % p
    answer = sum(a * b for a, b in zip(elementary, coefficients)) % p
    if answer not in (0, 1):
        raise ValueError("the supplied coefficients did not give a Boolean answer")
    return answer ^ adjustment
