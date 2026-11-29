"""Exact signed-pair, product-distance and fair score controls."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod


def named_pair_counts(banks, rows):
    counts = [0] * 4
    for left, right, signs in rows:
        for x, y in product(banks[left], banks[right]):
            counts[(2 * x + y) ^ signs] += 1
            counts[(2 * x + y) ^ signs ^ 3] += 1
    assert counts[0] == counts[3] and counts[1] == counts[2]
    return counts


def product_check(positive, negative, a, b):
    marginals = [positive] * a + [negative] * b
    total = prod(map(sum, marginals))
    alphabet = 4 ** (a + b)
    distance_numerator = 0
    opposition_words = 0
    random_failures = 0
    for word in product(range(4), repeat=a + b):
        count = prod(law[atom] for law, atom in zip(marginals, word))
        distance_numerator += abs(alphabet * count - total)
        plus, minus = word[:a], word[a:]
        opposition_words += all(x in (1, 2) for x in plus) or all(x in (1, 2) for x in minus)
        random_failures += min(plus.count(0), minus.count(0))

    tv = Fraction(distance_numerator, 2 * alphabet * total)
    quarter = Fraction(1, 4)
    assert tv <= sum(2 * abs(Fraction(law[0], sum(law)) - quarter) for law in marginals)
    assert Fraction(opposition_words, alphabet) == Fraction(1, 2**a) + Fraction(1, 2**b) - Fraction(1, 2**(a+b))
    direct = sum(min(i, j) * comb(a, i) * comb(b, j) * 3 ** (a+b-i-j)
                 for i in range(a + 1) for j in range(b + 1))
    assert random_failures == direct
    return tv


def main():
    prices = Counter()
    bank_words = ((0, 0), (0, 1), (1, 0), (1, 1))
    for banks in product(bank_words, repeat=3):
        positive = named_pair_counts(banks, [(0, 1, 0), (1, 2, 2)])
        negative = named_pair_counts(banks, [(2, 0, 1), (1, 0, 3)])
        for a, b in ((1, 2), (2, 2), (2, 3)):
            prices[product_check(positive, negative, a, b)] += 1
    assert 0 in prices and any(0 < x < 1 for x in prices)
    print(f"{sum(prices.values())} exact full-word laws, {len(prices)} distinct TV distances")


if __name__ == "__main__":
    main()
