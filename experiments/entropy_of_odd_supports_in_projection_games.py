"""Exact binary marginal fibers and optimal completion of randomized left supports."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod


def apply_columns(word, columns):
    result = 0
    while word:
        bit = word & -word
        result ^= columns[bit.bit_length()-1]
        word ^= bit
    return result


def decoration_fibers():
    # One right vertex, two independent ports, two-to-one base projections.
    maps = ((0, 0, 1, 1), (0, 1, 0, 1))
    columns = []
    for label, c, h in product(range(4), range(2), range(2)):
        columns.append((1 << label) | (1 << (4+2*maps[0][label]+c))
                       | (1 << (8+2*maps[1][label]+h)))
    fibers = Counter(apply_columns(b, columns)
                     for b in range(1 << len(columns)) if b.bit_count() % 2)
    total = 0
    for base in range(16):
        if base.bit_count() % 2 == 0:
            continue
        projections = [apply_columns(base, [1 << label for label in m]) for m in maps]
        expected = set()
        for left0, left1 in product(range(16), repeat=2):
            bases = [sum((((bits >> (2*i)) & 3).bit_count() % 2) << i for i in range(2))
                     for bits in (left0, left1)]
            if bases == projections:
                expected.add(base | (left0 << 4) | (left1 << 8))
        actual = {key for key in fibers if (key & 15) == base}
        assert actual == expected
        assert len({fibers[key] for key in expected}) == 1
        total += len(expected)
    assert sum(fibers.values()) == 32768
    return total, sum(fibers.values())


def selection_law(base, k):
    choices = [range(bit, k+1, 2) for bit in base]
    probabilities = [Fraction() for bit in base]
    for weights in product(*choices):
        mass = Fraction(prod(comb(k, w) for w in weights), 2**(len(base)*(k-1)))
        assert sum(weights) > 0
        for i, count in enumerate(weights):
            probabilities[i] += mass*Fraction(count, sum(weights))
    assert sum(probabilities) == 1
    return probabilities


def best_response_tests():
    # On replicated left copies mapped identically to one shared right question,
    # choose the most frequent old label. Its decoration tuple fits every copy.
    checked = 0
    for base in ((0, 0, 1), (1, 1, 1)):
        for k in (2, 3, 4):
            p = selection_law(base, k)
            for n in range(1, 8):
                direct = sum(prod(p[i] for i in word)
                             for word in product(range(3), repeat=n)
                             if max(Counter(word).values()) > n/2)
                binom = sum(comb(n, m) * x**m * (1-x)**(n-m)
                            for x in p for m in range(n//2+1, n+1))
                assert direct == binom
                checked += 1
    p = selection_law((1, 0, 0, 0), 5)
    n = 81
    tail = sum(comb(n, m) * x**m * (1-x)**(n-m)
               for x in p for m in range(54, n+1))
    assert tail < Fraction(1, 10**12)
    return checked, float(tail)


if __name__ == "__main__":
    print("Attainable projected records, uniform odd-vector fibers:", *decoration_fibers())
    count, tail = best_response_tests()
    print(f"{count} exhaustive best responses; success at two-thirds of 81 copies: {tail:.4g}")
