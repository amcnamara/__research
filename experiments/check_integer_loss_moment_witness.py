"""Independent rational checks of integer loss certificates and Walsh witness extraction."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import prod
from random import Random

from affine_residuals_at_five_row_junctions import (
    AffineResidual, discrete_free_word, independent_pins, original_promise_score,
)
from check_parity_scores_at_five_row_junctions import realize_source_word
from integer_loss_moment_witness import integer_certificate, matching_loss_law
from parity_scores_at_five_row_junctions import SourcePackets
from signed_pair_summaries_on_affine_sat import clauses_for


def population_moments(losses):
    """Raw moments of V for a population given by positive integer frequencies."""
    size = sum(losses.values())
    return tuple(Fraction(sum(count * v**j for v, count in losses.items()), size)
                 for j in range(4))


def multiply_by_linear(polynomial, root):
    result = [0] * (len(polynomial) + 1)
    for j, coefficient in enumerate(polynomial):
        result[j] -= root * coefficient
        result[j + 1] += coefficient
    return result


@lru_cache(maxsize=None)
def interpolation_weights(nodes):
    """Each row is a numerator and denominator of a Lagrange cardinal polynomial."""
    rows = []
    for node in nodes:
        others = [v for v in nodes if v != node]
        numerator = [1]
        for v in others:
            numerator = multiply_by_linear(numerator, v)
        rows.append((numerator, prod(node - v for v in others)))
    return rows


def supported_on(nodes, moments):
    weights = []
    for coefficients, denominator in interpolation_weights(nodes):
        weight = sum(c * m for c, m in zip(coefficients, moments)) / denominator
        if weight < 0:
            return False
        weights.append(weight)
    # Interpolation enforces degrees 0,...,len(nodes)-1. Check the remaining ones.
    return all(sum(weight * v**j for v, weight in zip(nodes, weights)) == moments[j]
               for j in range(len(nodes), 4))


def feasible_without_passing(moments, e, lower):
    allowed = range(lower, e + 1)
    return any(supported_on(nodes, moments)
               for size in range(1, min(4, len(allowed)) + 1)
               for nodes in combinations(allowed, size))


def certified(losses, e, lower):
    moments = population_moments(losses)
    scaled = tuple(8**j * m for j, m in enumerate(moments))
    answer = integer_certificate(scaled, e, lower)
    law = matching_loss_law(scaled, e, lower)
    assert (answer is None) == (law is not None)
    if law is not None:
        assert 1 <= len(law) <= 4 and all(lower <= v <= e for v in law)
        assert all(isinstance(v, int) for v in law)
        assert all(isinstance(p, (int, Fraction)) and p >= 0 for p in law.values())
        assert all(sum(p * v**j for v, p in law.items()) == m for j, m in enumerate(moments))
    if answer is not None:
        assert 1 <= len(answer) <= 4
        assert all(isinstance(c, (int, Fraction)) for c in answer)
        assert all(sum(c * v**j for j, c in enumerate(answer)) >= 0
                   for v in range(lower, e + 1))
        assert sum(c * m for c, m in zip(answer, moments)) < 0
    return answer is not None


def hull_controls():
    tests = separated = ambiguous = 0
    for e in range(7):
        for size in range(1, 9 if e <= 4 else 5):
            for atoms in combinations_with_replacement(range(e + 1), size):
                losses = Counter(atoms)
                moments = population_moments(losses)
                for lower in range(e + 3):
                    separated_here = certified(losses, e, lower)
                    assert separated_here != feasible_without_passing(moments, e, lower)
                    separated += separated_here
                    ambiguous += min(atoms) < lower and not separated_here
                    tests += 1
    # Equal first three moments with and without a zero. A tiny rational
    # perturbation off the lower facet has a strict certificate.
    even = {0: 1, 2: 6, 4: 1}
    odd = {1: 4, 3: 4}
    assert population_moments(even) == population_moments(odd)
    assert not certified(even, 4, 1) and not certified(odd, 4, 1)
    big = 1 << 120
    on_face = {1: big, 3: big, 4: big}
    beyond = {**on_face, 0: 1}
    within = {**on_face, 2: 1}
    for law, expected in ((on_face, False), (beyond, True), (within, False)):
        assert certified(law, 6, 1) == expected
        assert feasible_without_passing(population_moments(law), 6, 1) != expected
    assert ambiguous
    return tests, separated, ambiguous


def literal_losses(dimension, clauses):
    """Each literal is an affine free-bit form, stored as (mask, Boolean offset)."""
    return [sum(not any(((word & mask).bit_count() % 2) ^ bit for mask, bit in clause)
                for clause in clauses)
            for word in range(1 << dimension)]


def walsh_transform(values):
    size = len(values)
    levels = {}
    for mask in range(size):
        numerator = sum((-v if (mask & word).bit_count() % 2 else v)
                        for word, v in enumerate(values))
        coefficient, remainder = divmod(8 * numerator, size)
        assert remainder == 0
        if coefficient:
            levels[mask] = coefficient
    return levels


def extraction_controls():
    rng = Random(718032)
    tables = tests = passes = literal_words = nontrivial = 0
    for dimension in range(7):
        for trial in range(24):
            e = rng.randrange(1, 13) if trial else 0
            clauses = [[(rng.randrange(1 << dimension), rng.randrange(2)) for _ in range(3)]
                       for _ in range(e)]
            values = literal_losses(dimension, clauses)
            table = walsh_transform(values)
            # Move the observed free bits to sparse coordinates. The returned
            # word must name the original positions, including unused coordinates.
            positions = [2 * i + 1 for i in range(dimension)]
            def expand(mask):
                return sum(((mask >> i) & 1) << position for i, position in enumerate(positions))
            sparse = {expand(mask): c for mask, c in table.items()}
            losses = Counter(values)
            moments = population_moments(losses)
            for s in sorted({0, 1, e, 32, 32 * (e + 1), rng.randrange(65)}):
                lower = (3 * s + 31) // 32
                expected = certified(losses, e, lower)
                free = discrete_free_word(sparse, e, s)
                assert (free is not None) == expected
                if free is not None:
                    word = sum(((free >> position) & 1) << i for i, position in enumerate(positions))
                    assert 0 <= free and 32 * values[word] < 3 * s
                    passes += 1
                    nontrivial += 32 * moments[1] >= 3 * s
                tests += 1
            tables += 1
            literal_words += len(values)
    assert nontrivial
    return tables, literal_words, tests, passes, nontrivial


def verify_fixture(ordinary, intact, histogram, j, expected_matrix, expected_cubic, expected_credits):
    rows = intact + ordinary
    source = SourcePackets.recognize(rows)
    size = len(rows)
    assert len(source.ordinary) == len(ordinary) and 4 * len(source.equations) == len(intact)
    names = len(source.names)
    assert tuple(source.names) == tuple(range(1, names + 1))

    def literal_loss(word, clauses):
        return sum(not any(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row) for row in clauses)

    losses = Counter(literal_loss(w, ordinary) for w in range(1 << names) if literal_loss(w, intact) == 0)
    words = sum(losses.values())
    assert words == sum(histogram)
    assert [losses[i] for i in range(max(losses)+1)] == histogram
    moments = population_moments(losses)
    lower = (3 * size + 31) // 32
    for threshold in (Fraction(3 * size, 32), lower):
        a, b, c = (words * (moments[i+1] - threshold * moments[i]) for i in range(3))
        assert a > 0 and a * c > b * b
    assert (a, b, c) == expected_matrix
    assert sum(count * (v - lower) * (v - j) * (v - j - 1)
               for v, count in losses.items()) == expected_cubic < 0
    assert certified(losses, len(ordinary), lower)
    fiber = AffineResidual.from_source(source)
    assert 1 << len(fiber.directions) == words and set(fiber.local_ranks) == {3}
    _, pins = independent_pins(fiber.table)
    credits = max(abs(c) for h, c in fiber.table.items() if h), sum(abs(fiber.table[h]) for h in pins)
    assert credits == expected_credits and 4 * (fiber.table[0] - max(credits)) >= 3 * size
    free = discrete_free_word(fiber.table, len(ordinary), size)
    assert free is not None
    word = fiber.lift(free)
    loss = literal_loss(word, rows)
    assert loss == 0 and 32 * loss < 3 * size
    print_lengths = []
    for decorated in (False, True):
        original, _ = original_promise_score(source, decorated)
        assert original == word
        print_lengths.append(realize_source_word(rows, original, decorated))
    return names, size, loss, print_lengths


def signed_clause_fixtures():
    def signed_rows(names, count, omit, sign):
        scopes = [mask for mask in range(1 << names) if mask.bit_count() == 3 and mask != omit]
        rows = []
        for i, scope in enumerate(scopes[:count]):
            sites = [b + 1 for b in range(names) if (scope >> b) & 1]
            corner = sign(i)
            rows.append(tuple(-v if (corner >> b) & 1 else v for b, v in enumerate(sites)))
        return rows

    rows = signed_rows(7, 32, 0, lambda i: 1 + ((16*i*i + 21*i + 8) % 31) % 7)
    integer_gap = verify_fixture(rows, [], [1, 0, 14, 40, 36, 19, 7, 7, 2, 2],
                                 6, (128, 816, 5210), -22, (4, 4))
    rows = signed_rows(8, 42, 0, lambda i: 1 + ((i + 17) % 23) % 7)
    histogram = [1, 2, 13, 25, 55, 63, 43, 23, 13, 8, 7, 1, 0, 0, 0, 2]
    first = verify_fixture(rows, [], histogram, 8, (320, 2784, 24282), -6, (6, 6))
    intact = clauses_for([(7, 8, 9)], 0)
    rows = signed_rows(9, 81, 448, lambda i: 1 + ((2*i*i + 10*i) % 11) % 7)
    histogram = [1, 0, 0, 0, 1, 5, 11, 19, 53, 43, 29, 21, 24, 15, 8, 6, 7, 5, 5, 1, 1, 1]
    second = verify_fixture(rows, intact, histogram, 14, (544, 8016, 118146), -78, (11, 13))
    return integer_gap, first, second


if __name__ == "__main__":
    print("Hull comparisons, strict separators and ambiguous populations", hull_controls())
    print("Walsh tables, literal words, extractions, passes and passes above the mean threshold",
          extraction_controls())
    print("Signed fixture names, rows, extracted literal loss and both microscopic row counts",
          signed_clause_fixtures())
