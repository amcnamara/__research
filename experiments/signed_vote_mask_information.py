"""Evaluate a finite flip transcript's order-two divergence from its orbit average."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
from random import Random


def transcript_type(transcript, parts):
    """Within each part, a site is labeled by its column of bits across candidates."""
    return tuple(tuple(sorted(Counter(tuple((word >> site) & 1 for word in transcript)
                                      for site in part).items()))
                 for part in parts)


def orbit_size(key):
    size = 1
    for part in key:
        counts = [count for _, count in part]
        size *= factorial(sum(counts)) // prod(factorial(c) for c in counts)
    return size


def order_two_factor(probabilities, parts):
    """Return exp(D2(Q || sym(Q))) without enumerating the coordinate permutations."""
    if sum(probabilities.values()) != 1 or any(p < 0 for p in probabilities.values()):
        raise ValueError("expected a probability table")
    masses = defaultdict(Fraction)
    squares = defaultdict(Fraction)
    for transcript, probability in probabilities.items():
        if probability:
            key = transcript_type(transcript, parts)
            masses[key] += probability
            squares[key] += probability**2
    return sum(orbit_size(key)*squares[key]/masses[key] for key in masses)


def relabel(word, mapping):
    return sum(((word >> i) & 1) << j for i, j in enumerate(mapping))


def check_group_average():
    rng = Random(865214)
    cases = events = 0
    for n, length in product((2, 3), (1, 2, 3)):
        parts = [tuple(range(i*n, (i+1)*n)) for i in range(3)]
        transforms = [a+b+c for a, b, c in product(*(permutations(part) for part in parts))]
        for _ in range(4):
            draws = Counter(tuple(rng.randrange(1 << (3*n)) for _ in range(length))
                            for _ in range(16))
            law = {record: Fraction(count, 16) for record, count in draws.items()}
            averaged = defaultdict(Fraction)
            for record, mass in law.items():
                unit = mass/len(transforms)
                for move in transforms:
                    averaged[tuple(relabel(word, move) for word in record)] += unit
            factor = order_two_factor(law, parts)
            assert factor == sum(p*p/averaged[record] for record, p in law.items())
            for target in (0, next(iter(law))[0], next(reversed(law))[0]):
                p = sum(p for record, p in law.items() if target in record)
                q = sum(p for record, p in averaged.items() if target in record)
                assert p*p <= factor*q
                events += 1
            cases += 1
    return cases, events


def check_rare_target():
    parts = [(0, 1), (2, 3), (4, 5)]
    # Target records have a named helper as well as a nonconstant relative mask.
    target = {(21, 0): Fraction(1, 4), (21, 1): Fraction(1, 8),
              (22, 1): Fraction(1, 4), (41, 0): Fraction(3, 8)}
    for budget in range(1, 65):
        law = {record: p/budget for record, p in target.items()}
        law[0, 0] = 1-Fraction(1, budget)
        assert sum(p*p/law[record] for record, p in target.items()) == budget
        masks = defaultdict(Fraction)
        target_masks = defaultdict(Fraction)
        for (word, helper), p in law.items():
            masks[word,] += p
        for (word, helper), p in target.items():
            target_masks[word,] += p
        # Zero has a singleton orbit disjoint from the target records' orbits.
        assert order_two_factor(masks, parts) == (
            budget-1+order_two_factor(target_masks, parts))/budget
    return 64


if __name__ == "__main__":
    print("simultaneous transcript orbit averages, event bounds", *check_group_average())
    print("rare full-law mixtures and helper-resolved second moments", check_rare_target())
