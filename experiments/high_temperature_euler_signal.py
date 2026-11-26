"""Finite exact checks of the positive cyclic SAT partition and its marginal laws."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

A = 341
W = 3 * A + 1


def reference_law(pattern, activities):
    """Sum raw spin weights, centered deformations scaled by 3^m, and one Gibbs numerator."""
    m = len(pattern)
    label_histogram = Counter()
    partition = deformed_scaled = first_numerator = 0
    for spins in product(range(3), repeat=m):
        labels = tuple((spins[i] - pattern[i] * spins[(i + 1) % m]) % 3
                       for i in range(m))
        indicators = tuple(int(y == (i == 0)) for i, y in enumerate(labels))
        label_histogram[labels] += 1
        weight = prod(A + hit for hit in indicators)
        partition += weight
        first_numerator += indicators[0] * weight
        deformed_scaled += prod(W + z * (3 * hit - 1)
                                for z, hit in zip(activities, indicators))
    return partition, deformed_scaled, first_numerator, label_histogram


def check_patterns():
    counts = Counter()
    for m in range(3, 6):
        for pattern in product(range(2), repeat=m):
            active = int(all(pattern))
            activities = [(-2, 3, 1, 2, -1)[i] for i in range(m)]
            raw, deformed, numerator, histogram = reference_law(pattern, activities)
            assert all(frequency == (3 if active else 1)
                       for frequency in histogram.values())
            assert set(histogram) == {y for y in product(range(3), repeat=m)
                                      if not active or sum(y) % 3 == 0}
            assert raw == W ** m - active
            assert deformed == 3 ** m * (W ** m - active * prod(activities))
            assert numerator == (A + 1) * (W ** (m - 1) - active)
            for mask in range((1 << m) - 1):
                selected = [i for i in range(m) if mask >> i & 1]
                marginal = Counter()
                for labels, frequency in histogram.items():
                    marginal[tuple(labels[i] for i in selected)] += frequency
                assert len(marginal) == 3 ** len(selected)
                assert set(marginal.values()) == {3 ** (m - len(selected))}
                counts['proper_joint_laws'] += 1
            counts['clause_patterns'] += 1
        for activities in ((0,) + (2,) * (m - 1), (1,) * m):
            _, deformed, _, _ = reference_law((1,) * m, activities)
            assert deformed == 3 ** m * (W ** m - prod(activities))
    return counts


def evaluates(word, clause):
    return any(word[abs(literal) - 1] == (literal > 0) for literal in clause)


def assignments(n):
    return product((0, 1), repeat=n)


def split_occurrences(n, clauses):
    """Keep one representative per declared variable and split its later occurrences."""
    copies = [[] for _ in range(n)]
    last_variable = n
    replacements = []
    for clause in clauses:
        replacement = []
        for literal in clause:
            original = abs(literal)
            if copies[original - 1]:
                last_variable += 1
                new_variable = last_variable
            else:
                new_variable = original
            copies[original - 1].append(new_variable)
            replacement.append(new_variable if literal > 0 else -new_variable)
        replacements.append(replacement)
    for group in copies:
        if len(group) >= 2:
            replacements.extend((-a, b) for a, b in zip(group, group[1:] + group[:1]))
    return last_variable, replacements


def check_formulas():
    formulas = (
        (2, [(1,), (2,), (1, 2)]),
        (2, [(1,), (-1,), (2,)]),
        (3, [(1, 2), (-1, 3), (1, -3)]),
        (4, [(1, -1, 2), (-1, 2), (2, 3)]),
        (3, [(), (1,), (2,)]),
        (3, [(1, -1), (2, -2), (3, -3)]),
    )
    models = []
    for n, clauses in formulas:
        m = len(clauses)
        word_models = set()
        total = first_numerator = 0
        for word in assignments(n):
            pattern = tuple(evaluates(word, c) for c in clauses)
            if all(pattern):
                word_models.add(word)
            part, _, first, _ = reference_law(pattern, [1] * m)
            total += part
            first_numerator += first
        model_count = len(word_models)
        models.append(model_count)
        baseline = 2 ** n * W ** m
        assert total == baseline - model_count
        assert (-total) % (2 ** (n + 1)) == model_count
        valuation = (total & -total).bit_length() - 1
        assert (valuation <= n) == bool(model_count)
        base_prob = Fraction(A + 1, W)
        actual_prob = Fraction(first_numerator, total)
        assert base_prob - actual_prob == ((A + 1) * (1 - Fraction(1, W))
                                           * model_count / total)
        new_n, split = split_occurrences(n, clauses)
        occurrences = Counter(abs(v) for c in split for v in c)
        assert max(occurrences.values(), default=0) <= 3
        recovered = Counter(word[:n] for word in assignments(new_n)
                            if all(evaluates(word, c) for c in split))
        assert recovered == Counter({word: 1 for word in word_models})
    return models


def check_commuting_companion():
    v = [1, -1, 0]
    w = [1, 0, -1]
    mat = [[[A + c * a * b for b in w] for a in v] for c in (0, 1)]
    def matmul(left, right):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)]
                for row in left]
    assert matmul(*mat) == matmul(*reversed(mat))
    patterns = 0
    for m in range(3, 7):
        for choices in product((0, 1), repeat=m):
            out = mat[choices[0]]
            for choice in choices[1:]:
                out = matmul(out, mat[choice])
            assert sum(row[i] for i, row in enumerate(out)) == (3 * A) ** m + all(choices)
            patterns += 1
    return patterns


def check_connected_family():
    h = 8
    m = 2 * h
    edges = {(i, (i + 1) % m) for i in range(m)}
    edges.update((i, h + i) for i in range(h))
    count = 0
    for selected in combinations(range(h, m), h // 2):
        vertices = set(range(h)) | set(selected)
        reached = {0}
        while True:
            previous = len(reached)
            for a, b in edges:
                if a in vertices and b in vertices and (a in reached or b in reached):
                    reached.update((a, b))
            if len(reached) == previous:
                break
        assert reached == vertices
        count += 1
    assert count == comb(h, h // 2)
    return count


def check_positive_queries():
    rng = Random(113)
    words = tuple(assignments(3))
    cases = 0
    for witness in (None,) + words:
        for trial in range(5):
            mass = [rng.randrange(1, 8) for _ in words]
            joint = Fraction()
            for word, original_weight in zip(words, mass):
                pattern = tuple(int(witness is not None and word[i] == witness[i])
                                for i in range(3))
                weights = [[rng.randrange(1, 12) for _ in range(3)] for _ in range(3)]
                denominator = prod(map(sum, weights))
                inner = 0
                for spins in product(range(3), repeat=3):
                    labels = [(spins[i] - pattern[i] * spins[(i + 1) % 3]) % 3
                              for i in range(3)]
                    inner += prod(weights[i][v] for i, v in enumerate(labels))
                independent = sum(prod(weights[i][v] for i, v in enumerate(labels))
                                  for labels in product(range(3), repeat=3)
                                  if sum(labels) % 3 == 0)
                assert inner == (3 * independent if all(pattern) else denominator)
                joint += Fraction(original_weight * inner, sum(mass) * denominator)
            witness_mass = Fraction(mass[words.index(witness)], sum(mass)) if witness else 0
            assert abs(joint - 1) <= 2 * witness_mass
            cases += 1
    for m in range(3, 8):
        success_weight = sum(prod(12*m if v == (i == 0) else 1
                                  for i, v in enumerate(labels))
                             for labels in product(range(3), repeat=m) if sum(labels) % 3 == 0)
        assert Fraction(3 * success_weight, (12*m + 2) ** m) < Fraction(1, 2)
    return cases


if __name__ == '__main__':
    counts = check_patterns()
    print('clause patterns and proper joint laws', dict(counts))
    print('direct model counts and parsimonious copy checks', check_formulas())
    print('commuting transfer sequences', check_commuting_companion())
    print('connected candidate subsets at m=16', check_connected_family())
    influence = 12 * (Fraction(A + 1, A) ** 2 - 1)
    assert influence < Fraction(71, 1000)
    print('uniform Dobrushin bound', influence)
    print('adaptive-oracle building blocks, positive query cases', check_positive_queries())
