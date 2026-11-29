"""Finite controls for predicting an affine constraint at a site's last write."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random

from transposing_a_strict_selector_majority import selector


def basis(words):
    pivots = {}
    for word in words:
        while word:
            top = word.bit_length() - 1
            if top not in pivots:
                pivots[top] = word
                break
            word ^= pivots[top]
    return tuple(pivots.values())


def dimensions(words, fixed):
    origin = min(words)
    directions = tuple(word ^ origin for word in words)
    return len(basis(directions)), len(basis(word & fixed for word in directions))


def passive_words():
    return {
        sum((1 - selector(row + dr, col + dc, transpose)) << (6 * row + col)
            for row, col in product(range(6), repeat=2))
        for dr, dc, transpose in product(range(6), range(6), (False, True))
    }


def native_slices():
    words = passive_words()
    assert len(words) == 36 and all(word.bit_count() == 4 for word in words)
    fixed_sets = {0}
    for word in words:
        subset = word
        while subset:
            fixed_sets.add(subset)
            subset = (subset - 1) & word
    width = 36
    counts = [0] * 5
    orders = 0
    rng = Random(9721)
    for fixed in sorted(fixed_sets):
        rank, pinned_rank = dimensions(words, fixed)
        assert rank == 20 and pinned_rank == fixed.bit_count()
        counts[pinned_rank] += 1
        # Find which successive reveals increase the projection rank. Exactly
        # sixteen of the actual writes must satisfy a determined coordinate.
        for _ in range(4):
            free = [i for i in range(width) if not (fixed >> i & 1)]
            rng.shuffle(free)
            seen = fixed
            determined = 0
            for index in free:
                seen |= 1 << index
                new_rank = dimensions(words, seen)[1]
                determined += new_rank == pinned_rank
                pinned_rank = new_rank
            assert determined == 16
            orders += 1
            pinned_rank = fixed.bit_count()
    assert counts == [1, 36, 180, 144, 36]
    return counts, orders


def optimal_affine_probability(words, order, floor):
    """Best probability of membership with adaptive binary writes in [b,1-b]."""
    if not words:
        return Fraction(0)
    if not order:
        return Fraction(1)
    bit = 1 << order[0]
    children = sorted(optimal_affine_probability(
        tuple(w for w in words if bool(w & bit) == value), order[1:], floor)
        for value in (False, True))
    return floor * children[0] + (1 - floor) * children[1]


def forecast_controls():
    floor = Fraction(1, 5)
    checks = 0
    for words in ((1, 2, 4, 7), (0, 15), (3, 5, 9, 15), (1, 2, 13, 14)):
        width = max(words).bit_length()
        assert len(words) == 2**dimensions(words, 0)[0]
        for fixed in range(1 << width):
            remaining = [i for i in range(width) if not (fixed >> i & 1)]
            for values in sorted({w & fixed for w in words}):
                compatible = tuple(w for w in words if w & fixed == values)
                forced = len(remaining) - dimensions(compatible, 0)[0]
                for order in permutations(remaining):
                    assert optimal_affine_probability(compatible, order, floor) == (1-floor)**forced
                    checks += 1
    return checks


def interleaved_law():
    # Two one-passive triples have an odd affine parity each. Start all passive.
    # Native updates in this small control can read bits from either triple.
    width = 6
    schedule = (0, 4, 1, 0, 2, 4, 3, 5, 0, 4, 2, 1, 5)
    weights = {(1 << width) - 1: 1}
    checks = 0
    for time, site in enumerate(schedule, start=1):
        following = {}
        bit = 1 << site
        for word, mass in weights.items():
            others = word & ~bit
            p = 1 + (others.bit_count() + (others & 21).bit_count()**2 + site) % 4
            for value, numerator in ((others, 5-p), (others | bit, p)):
                following[value] = following.get(value, 0) + mass * numerator
        weights = following
        assert sum(weights.values()) == 5**time
        for allowed_bad in range(2):
            actual = sum(mass for word, mass in weights.items()
                         if sum(((word >> offset) & 7).bit_count() != 1
                                for offset in (0, 3)) <= allowed_bad)
            bound = sum(comb(2, k) * 4**(2-k) for k in range(allowed_bad+1))
            assert actual * 25 <= 5**time * bound
            checks += 1
    return checks


if __name__ == "__main__":
    print("Actual untouched sets by size and ordered rank calculations", native_slices())
    print("Optimal sequential affine probabilities", forecast_controls())
    print("Interleaved dependent terminal comparisons", interleaved_law())
