"""Finite checks of the decorated Sylow orbit count and deck application."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial


def compose(left, right):
    return tuple(left[x] for x in right)


def group_closure(degree, generators):
    identity = tuple(range(degree))
    seen = {identity}
    stack = [identity]
    while stack:
        current = stack.pop()
        for generator in generators:
            other = compose(current, generator)
            if other not in seen:
                stack.append(other)
                seen.add(other)
    return sorted(seen)


def sylow_symmetric(degree, prime):
    generators = []
    child = 1
    while child * prime <= degree:
        size = child * prime
        for start in range(0, degree - size + 1, size):
            perm = list(range(degree))
            for i in range(size):
                perm[start + i] = start + (i + child) % size
            generators.append(tuple(perm))
        child = size
    group = group_closure(degree, generators)
    expected = 1
    order = factorial(degree)
    while order % prime == 0:
        expected *= prime
        order //= prime
    assert len(group) == expected
    return group


def move_word(word, permutation):
    return sum(1 << permutation[i] for i in range(len(permutation))
               if (word >> i) & 1)


def edge_action(n, group):
    edges = list(combinations(range(n), 2))
    index = {e: i for i, e in enumerate(edges)}
    return [tuple(index[tuple(sorted((g[a], g[b])))] for a, b in edges) for g in group]


def word_orbits(degree, group):
    representative = {}
    for word in range(1 << degree):
        if word not in representative:
            for g in group:
                representative[move_word(word, g)] = word
    return representative


def extended_gcd(a, b):
    if not b:
        return a, 1, 0
    g, x, y = extended_gcd(b, a % b)
    return g, y, x - (a // b) * y


def bezout(values):
    current = values[0]
    coefficients = [1]
    for value in values[1:]:
        current, left, right = extended_gcd(current, value)
        coefficients = [left * x for x in coefficients] + [right]
    assert current == 1 and sum(a * b for a, b in zip(values, coefficients)) == 1
    return coefficients


def sylow_path_counts(degree, whole, subgroup, full_classes):
    """Actually test coset minima for every candidate fixing permutation."""
    small_classes = word_orbits(degree, subgroup)
    result = Counter()
    raw_reps = Counter()
    candidates = 0
    for word in sorted(set(small_classes.values())):
        stabilizer = [s for s in subgroup if move_word(word, s) == word]
        whole_stabilizer = [g for g in whole if move_word(word, g) == word]
        passed = sum(g == min(compose(s, g) for s in stabilizer) for g in whole_stabilizer)
        assert passed == len(whole_stabilizer) // len(stabilizer)
        result[full_classes[word]] += passed
        raw_reps[full_classes[word]] += 1
        candidates += len(whole_stabilizer)
    index = len(whole) // len(subgroup)
    assert all(value == index for value in result.values())
    assert set(result) == set(full_classes.values())
    return result, raw_reps, candidates


def canonical_deck(graph, n):
    edges = list(combinations(range(n), 2))
    card_edges = list(combinations(range(n - 1), 2))
    full_index = {edge: i for i, edge in enumerate(edges)}
    card_group = edge_action(n - 1, permutations(range(n - 1)))
    deck = []
    for deleted in range(n):
        others = [i for i in range(n) if i != deleted]
        card = sum(1 << j for j, (a, b) in enumerate(card_edges)
                   if graph >> full_index[others[a], others[b]] & 1)
        deck.append(min(move_word(card, g) for g in card_group))
    return tuple(sorted(deck))


def check_symmetric(n, edges):
    whole = list(permutations(range(n)))
    primes = [p for p in (2, 3, 5) if p <= n]
    subgroups = [sylow_symmetric(n, p) for p in primes]
    if edges:
        whole = edge_action(n, whole)
        subgroups = [edge_action(n, subgroup) for subgroup in subgroups]
    degree = len(whole[0])
    full_classes = word_orbits(degree, whole)
    reps = sorted(set(full_classes.values()))
    indices = [len(whole) // len(subgroup) for subgroup in subgroups]
    coefficients = bezout(indices)
    decorated = []
    candidates = 0
    for subgroup in subgroups:
        counts, undecorated, tested = sylow_path_counts(degree, whole, subgroup, full_classes)
        decorated.append(counts)
        candidates += tested
        if n == 4 and not edges and subgroup is subgroups[0]:
            assert undecorated[3] == 2 and counts[3] == 3
    for rep in reps:
        assert sum(coeff * counts[rep] for coeff, counts in zip(coefficients, decorated)) == 1

    deck_instances = 0
    if edges and n >= 4:
        grouped = defaultdict(list)
        for rep in reps:
            grouped[canonical_deck(rep, n)].append(rep)
        card_classes = word_orbits(comb(n - 1, 2), edge_action(n - 1, permutations(range(n - 1))))
        for deck in combinations_with_replacement(sorted(set(card_classes.values())), n):
            group = grouped[deck]
            expected = len(group)
            path_sums = [sum(weights[rep] for rep in group) for weights in decorated]
            assert sum(c * a for c, a in zip(coefficients, path_sums)) == expected
            deck_instances += 1
    return len(reps), len(reps) * len(primes), candidates, deck_instances


def main():
    totals = [0] * 4
    for n in range(3, 6):
        for edges in (False, True):
            totals = [a + b for a, b in zip(totals, check_symmetric(n, edges))]
    print("Full orbit types, prime/orbit identities, fixing permutation candidates, decks", totals)

    checks = 0
    for odd_index in range(1, 20, 2):
        for c in range(65):
            for h in range(1, 5):
                count = odd_index * c
                parity = sum(comb(count, j) for j in range(1, min(count, (1 << h) - 1) + 1)) % 2
                assert parity == bool(c % (1 << h))
                checks += 1
    print("Decorated multiplicity identities", checks)


if __name__ == "__main__":
    main()
