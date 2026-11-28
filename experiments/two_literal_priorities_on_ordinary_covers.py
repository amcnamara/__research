"""Choose binary subclauses of a signed source and recover a verified original word."""

from collections import Counter
from fractions import Fraction
from itertools import chain
from random import SystemRandom

from sampling_a_random_clause_forest import implication_components


def occurrences(rows):
    counts = Counter()
    for row in rows:
        if len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row:
            raise ValueError("expected a proper signed source triple")
        counts.update(map(abs, row))
    if not counts:
        raise ValueError("expected a nonempty source")
    return counts


def selected_pair(row, removed):
    return tuple(lit for lit in row if abs(lit) != removed)


def independent_pairs(rows, rng=None):
    rng = SystemRandom() if rng is None else rng
    return tuple(selected_pair(row, sorted(map(abs, row))[rng.randrange(3)]) for row in rows)


def priority_pairs(rows, order):
    rank = {v: i for i, v in enumerate(order)}
    if len(rank) != len(order) or rank.keys() != {abs(lit) for row in rows for lit in row}:
        raise ValueError("the priority must order every source name once")
    return tuple(selected_pair(row, min(map(abs, row), key=rank.__getitem__)) for row in rows)


def degree_biased_order(rows, bias=1, rng=None):
    """Exact ordering of exponential clocks with rational rate bias on maximum-degree names."""
    rng = SystemRandom() if rng is None else rng
    bias = Fraction(bias)
    if bias <= 0:
        raise ValueError("priority rates must be positive")
    counts = occurrences(rows)
    highest = max(counts.values())
    high = [v for v in counts if counts[v] == highest]
    ordinary = [v for v in counts if counts[v] != highest]
    rng.shuffle(high)
    rng.shuffle(ordinary)
    order = []
    while high and ordinary:
        fast = bias.numerator * len(high)
        total = fast + bias.denominator * len(ordinary)
        bucket = high if rng.randrange(total) < fast else ordinary
        order.append(bucket.pop())
    return tuple(order + high + ordinary)


def highest_degree_pairs(rows):
    counts = occurrences(rows)
    pairs = []
    for row in rows:
        largest = max(counts[abs(lit)] for lit in row)
        top = [abs(lit) for lit in row if counts[abs(lit)] == largest]
        if len(top) != 1:
            return None
        pairs.append(selected_pair(row, top[0]))
    return tuple(pairs)


def verified_word(rows, pairs):
    """Solve the actual selected implication graph and check every original source clause."""
    if pairs is None:
        return None
    if len(pairs) != len(rows) or any(len(pair) != 2 or len(set(pair)) != 2 or
                                     not set(pair) <= set(row) for row, pair in zip(rows, pairs)):
        raise ValueError("each chosen pair must be a binary subclause of its own source row")
    names = sorted(occurrences(rows))
    number = {v: i for i, v in enumerate(names, 1)}
    compact = [tuple(number[abs(lit)] if lit > 0 else -number[-lit] for lit in pair)
               for pair in pairs]
    component = implication_components(len(names), compact)
    if any(component[i] == component[-i] for i in number.values()):
        return None
    word = {v: int(component[i] > component[-i]) for v, i in number.items()}
    if any(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in chain(pairs, rows)):
        raise ArithmeticError("the implication word failed its original verifier")
    return word
