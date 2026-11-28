"""Check terminal congruences and optimal integer weak-path multiplicities."""

from fractions import Fraction
from itertools import combinations, product


def graph_transmissions():
    complete = list(combinations(range(5), 2))
    outputs = set()
    cases = 0
    for mask in range(1 << len(complete)):
        edges = [edge for j, edge in enumerate(complete) if mask >> j & 1]
        # Even words fix vertex zero. The all-zero word always has cut size zero.
        cut_sizes = {
            word: sum(((word >> u) ^ (word >> v)) & 1 for u, v in edges)
            for word in range(0, 32, 2)
        }
        if list(cut_sizes.values()).count(0) != 1:
            continue
        total = sum(2**size for size in cut_sizes.values())
        for terminal in range(1, 5):
            opposite = [size for word, size in cut_sizes.items() if word >> terminal & 1]
            opposite_count = sum(2**size for size in opposite)
            modulus = 2 ** min(opposite)
            transmission = Fraction(total - 2 * opposite_count, total)
            assert total % 2 == 1 and opposite_count % modulus == 0
            assert (transmission.numerator - transmission.denominator) % (2 * modulus) == 0
            outputs.add(transmission)
            cases += 1
    assert all(-z not in outputs for z in outputs)
    assert min(outputs) < 0 < max(outputs)
    return cases, len(outputs)


def evaluate(coefficients, x):
    total = 0
    for coefficient in reversed(coefficients):
        total = total * x + coefficient
    return total


def multiples():
    coefficients = [1]
    cases = 0
    for h in range(1, 6):
        growth = 3 ** (2 * h - 1)
        coefficients = [
            a - growth * b for a, b in zip(coefficients + [0], [0] + coefficients)
        ]
        assert all(a * (-1) ** j > 0 for j, a in enumerate(coefficients))
        if h == 2:
            assert coefficients == [1, -30, 81]
        path_count = 1
        for r in range(h):
            pole = 3 ** (2 * r + 1)
            assert evaluate(coefficients, Fraction(1, pole)) == 0
            path_count *= 1 + pole
        assert sum(map(abs, coefficients)) == path_count == evaluate(coefficients, -1)
        first = Fraction(1)
        for k in range(1, h + 1):
            first *= 1 - Fraction(1, 3 ** (2 * k))
        assert evaluate(coefficients, Fraction(1, 3 ** (2 * h + 1))) == first
        for r in range(h, h + 7):
            assert 0 < evaluate(coefficients, Fraction(1, 3 ** (2 * r + 1))) < 1
        cases += 1

    # Exhaust all first-order alternatives with these bounded counts and lengths.
    small = 0
    for counts in product(range(5), repeat=4):
        polynomial = [a * (-1) ** j for j, a in enumerate(counts)]
        if sum(counts) > 0 and evaluate(polynomial, Fraction(1, 3)) == 0:
            assert sum(counts) % 4 == 0
            small += 1
    return cases, small


if __name__ == "__main__":
    print("Connected labelled terminal tests, distinct transmissions:", *graph_transmissions())
    print("Sharp orders, bounded alternative designs satisfying first order:", *multiples())
