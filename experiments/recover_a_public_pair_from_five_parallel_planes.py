"""Find the central equation of each five-plane relation, then try one word.

No group, prime, digit, coordinate order, shift or marked solution is provided.
Other satisfiable inputs, including ones admitting only noncentral choices, may
give None. The polynomial clock and final check also apply on those inputs.
"""
from collections import Counter, defaultdict
from itertools import combinations

from compressed_public_address_on_a_verified_sat_assignment import Selector
from recovering_prime_labels_from_partial_public_tables import read as recover


def center(p, allowed):
    if p < 11 or len(allowed) != 5*p*p:
        return []
    lookup = defaultdict(set)
    for a, b, c in allowed:
        lookup[a, b].add(c)
    windows = set(frozenset(row) for row in lookup.values())
    if len(windows) != p or any(len(row) != 5 for row in windows):
        return []
    pairs = Counter(e for row in windows for e in combinations(sorted(row), 2))

    def score(x, row):
        return sum(pairs[min(x, y), max(x, y)] for y in row if y != x)

    middle = {}
    for row in windows:
        costs = {x: score(x, row) for x in row}
        if sorted(costs.values()) != [10, 10, 13, 13, 14]:
            return []
        middle[row] = max(costs, key=costs.get)
    return [(x, y, middle[frozenset(row)]) for (x, y), row in lookup.items()]


def read(clauses):
    return recover(clauses, retain=center)


def proposal(clauses, sign):
    if sign not in (0, 1):
        raise ValueError("public mark")
    clauses = tuple(map(tuple, clauses))
    word = read(clauses)
    return None if word is None else Selector(word, clauses, sign)
