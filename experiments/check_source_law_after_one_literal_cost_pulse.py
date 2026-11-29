"""Verify the complete one-pulse source channel using literal energy differences."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, pi, sin
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from source_bits_after_a_literal_native_cost_pulse import (
    conditional_fields, sample_addressed_source, uniform_source_probabilities,
)


def multiply_histograms(a, b):
    result = Counter()
    for i, left in a.items():
        for j, right in b.items():
            result[i + j] += left * right
    return result


def predicted_difference(clauses, x, y):
    law = {0: Fraction(1)}
    for row in clauses:
        for literal in row:
            bit = abs(literal) - 1
            first = ((x >> bit) & 1) ^ (literal < 0)
            second = ((y >> bit) & 1) ^ (literal < 0)
            difference = second - first
            if difference:
                step = {0: Fraction(3, 8), difference: Fraction(4, 8),
                        2 * difference: Fraction(1, 8)}
                law = multiply_histograms(law, step)
    return law


def literal_differences(clause, decorated):
    anchor, last, blocks = print_native([clause], decorated)
    masks = literal_masks(blocks[0])
    tables = []
    reads = 0
    for root in (0, 1):
        histories = [Counter() for _ in range(64)]
        private_count = 1 << (last - anchor)
        for private in range(private_count):
            shared = (root << (anchor - 1)) | (private << anchor)
            energies = [loss(masks, shared | x) for x in range(8)]
            reads += len(energies)
            for x, ex in enumerate(energies):
                for y, ey in enumerate(energies):
                    histories[8 * x + y][ex - ey] += 1
        normalized = [{k: Fraction(v, private_count) for k, v in history.items()}
                      for history in histories]
        for x, y in product(range(8), repeat=2):
            assert normalized[8 * x + y] == predicted_difference([clause], x, y)
        tables.append(normalized)
    return reads, tables


def channel_controls():
    clauses = [(1, -2, 3), (-3, 2, -1)]
    reads = pairs = joined = 0
    for decorated in (False, True):
        tables = []
        for clause in clauses:
            used, table = literal_differences(clause, decorated)
            reads += used
            pairs += 128
            tables.append(table)
        for root, x, y in product(range(2), range(8), range(8)):
            idx = 8 * x + y
            observed = multiply_histograms(tables[0][root][idx], tables[1][root][idx])
            assert observed == predicted_difference(clauses, x, y)
            assert observed == {-k: weight for k, weight in observed.items()}
            joined += 1
    for gamma, beta in product((0, .1, pi / 3, 1.8, pi), (.2, pi / 4, 2.2)):
        assert set(uniform_source_probabilities(clauses, gamma, beta).values()) == {.5}
        probabilities = uniform_source_probabilities([clauses[0]], gamma, beta)
        sine = sum(weight * sin(gamma * power)
                   for power, weight in predicted_difference([clauses[0]], 0, 1).items())
        assert abs(probabilities[1] - (.5 + .5 * sin(2 * beta) * sine)) < 1e-12
        assert abs(probabilities[1] + probabilities[2] - 1) < 1e-12
    return reads, pairs, joined


def addressed_controls():
    clauses = [(1, 2, 3)]
    rng = Random(59731)
    cases = 0
    results = []
    for decorated in (False, True):
        anchor, last, blocks = print_native(clauses, decorated)
        rows = blocks[0]
        width = 7 if decorated else 5
        angles = [int(i in (0, width)) for i in range(len(rows))]
        sums = [Fraction(0)] * 3
        for private in range(1 << (last - 3)):
            word = {v: (private >> (v - 4)) & 1 for v in range(4, last + 1)}
            fields = conditional_fields(rows, {1, 2, 3}, word, angles)
            # An active guard has angle pi/2, and the X rotation has beta=pi/4.
            first, second = [(1 + Fraction(h)) / 2 for h in (fields[1], fields[2])]
            assert fields[1] in (0, 1) and fields[2] in (0, 1) and fields[3] == 0
            assert not (fields[1] and fields[2])
            for i, p in enumerate((first, second, first * second)):
                sums[i] += p
            cases += 1
        observed = [x / (1 << (last - 3)) for x in sums]
        assert observed == [Fraction(5, 8), Fraction(5, 8), Fraction(3, 8)]
        assert observed[2] - observed[0] * observed[1] == Fraction(-1, 64)
        draws = [sample_addressed_source(rows, {1, 2, 3}, [a * pi / 2 for a in angles],
                                         pi / 4, rng) for _ in range(8)]
        assert all(set(w) == {1, 2, 3} for w in draws)
        results.append(tuple(observed))
    return cases, results


def verifier_margin():
    counts = [comb(15, k) * 3 ** (15 - k) for k in range(16)]
    mu = sum(Fraction(min(i, j) * a * b, 4 ** 30)
             for i, a in enumerate(counts) for j, b in enumerate(counts))
    assert mu == Fraction(405989817103029675, 144115188075855872)
    assert mu - Fraction(45, 16) - Fraction(1, 500) > Fraction(1, 400)
    return mu, mu / 30


if __name__ == "__main__":
    print("Literal old/private energies, full single-clause entries and shared-anchor products",
          channel_controls())
    print("Addressed private branches and exact two-source moments", addressed_controls())
    print("Fair optimized star loss and loss per clause", verifier_margin())
