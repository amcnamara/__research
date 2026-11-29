"""Exact Walsh prices and affine projections used in the 18:00 SAT audit."""

from fractions import Fraction
from itertools import combinations
from math import comb


def bank_prices(size):
    """Unnormalized Walsh coefficients of all bank-count survival events."""
    return [
        [
            sum(
                (-1) ** (hit - selected) * comb(hit, selected)
                * sum(comb(size - hit, n) * 3 ** (size - hit - n)
                      for n in range(max(0, threshold - selected), size - hit + 1))
                for selected in range(hit + 1)
            )
            for threshold in range(1, size + 1)
        ]
        for hit in range(size + 1)
    ]


def prices(size):
    table = bank_prices(size)
    return {(i, j): Fraction(sum(a * b for a, b in zip(left, right)), 4 ** (2 * size))
            for i, left in enumerate(table) for j, right in enumerate(table)}


def small_literal_test():
    size = 3
    width = 4 * size
    vulnerable = 0b101101110010
    values = []
    for word in range(1 << width):
        shifted = word ^ vulnerable
        hits = [(shifted >> (2 * row)) & 3 == 0 for row in range(2 * size)]
        values.append(min(sum(hits[:size]), sum(hits[size:])))
    for exponent in range(width):
        step = 1 << exponent
        for start in range(0, len(values), 2 * step):
            for i in range(start, start + step):
                a, b = values[i], values[i + step]
                values[i], values[i + step] = a + b, a - b
    table = prices(size)
    for mask, value in enumerate(values):
        used = [bool((mask >> (2 * row)) & 3) for row in range(2 * size)]
        frame = (-1) ** ((mask & vulnerable).bit_count())
        assert Fraction(value, 1 << width) == frame * table[sum(used[:size]), sum(used[size:])]
    return len(values)


def signed_count_distribution(size, hit):
    """Direct signed row convolution, independent of the survival formula."""
    weights = [1]
    for row in range(size):
        # For a touched row the three noncritical atoms sum to -1.
        miss = -1 if row < hit else 3
        new = [0] * (len(weights) + 1)
        for i, value in enumerate(weights):
            new[i] += miss * value
            new[i + 1] += value
        weights = new
    return weights


def test_regular_prices():
    table = prices(15)
    counts = [signed_count_distribution(15, hit) for hit in range(16)]
    cutoff = Fraction(45, 16)
    for (a, b), coefficient in table.items():
        raw = sum(min(i, j) * x * y for i, x in enumerate(counts[a])
                  for j, y in enumerate(counts[b]))
        assert coefficient == Fraction(raw, 4**30)
    gap = table[0, 0] - cutoff
    crossings = {key for key, c in table.items() if key != (0, 0) and abs(c) > gap}
    assert crossings == {(1, 0), (0, 1), (2, 0), (0, 2), (1, 1)}
    assert max(abs(c) for k, c in table.items() if sum(k) >= 3) < Fraction(386, 10**6)
    assert table[0, 0] - table[1, 1] / 10000 - cutoff > Fraction(46, 10000)
    assert table[0, 0] - table[1, 1] < cutoff < table[0, 0] + table[1, 1]
    return table[0, 0], table[1, 1], gap


def subspace(rows):
    result = {0}
    for row in rows:
        result |= {x ^ row for x in result}
    return result


def projected_checks():
    """Stars on a path. Successive marks share one exterior and no cycle."""
    total = 8
    marks = [15 << (3 * i) for i in range(total)]
    # Add private endpoints for the other 28 rows around each star.
    sites = [x | (((1 << 56) - 1) << (3 * total + 1 + 56 * i))
             for i, x in enumerate(marks)]
    tests = 0
    for q in (1, 2, 3):
        for targets in combinations(range(total), q):
            if any(b - a < 3 for a, b in zip(targets, targets[1:])):
                continue
            union = 0
            for i in targets:
                union |= sites[i]
            for mask in range(1 << total):
                kept = [marks[i] for i in range(total) if mask >> i & 1]
                local = {v for v in subspace(kept) if not v & ~union}
                assert local == subspace(marks[i] for i in targets if mask >> i & 1)
                tests += 1
    # Two distinct four-site checks sharing three sites eliminate to a pair.
    assert 0b11000 in subspace([0b01111, 0b10111])
    return tests


if __name__ == "__main__":
    print("Literal signed Walsh entries:", small_literal_test())
    mean, cross, gap = test_regular_prices()
    print("256 bank types; fair mean, opposite-row price, cutoff gap:", mean, cross, gap)
    print("Exact checks on affine restrictions:", projected_checks())
