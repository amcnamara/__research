"""Find a low-loss OR word from the signed rows of a rainbow-promise instance."""

from fractions import Fraction
from itertools import permutations, product
from random import Random, SystemRandom

from mixed_nae_rounding_at_the_original_clause_cutoff import (
    GaussianQuantiles, conditional_mixed_word, feasible_vectors, rounded_word,
    tri_bad_interval,
)
from signed_population_classes_on_robust_row_inputs import loss


def cheaper_orientation(rows, word):
    reverse = {site: 1 - bit for site, bit in word.items()}
    return min((word, reverse), key=lambda candidate: loss(rows, candidate))


def passing_word(clauses, *, deterministic=False, coins=None):
    rows = tuple(tuple(row) for row in clauses)
    if not rows or any(len(row) != 3 or
                       any(type(lit) is not int or lit == 0 for lit in row) or
                       len({abs(lit) for lit in row}) != 3 for row in rows):
        raise ValueError("expected nonempty proper signed ternary clauses")
    margin = Fraction(1, 100)
    vectors, _ = feasible_vectors(rows, margin)
    if vectors is None:
        return None
    grid = GaussianQuantiles(256 * len(vectors) / margin)
    if deterministic:
        atoms = (grid.quantile(i) for i in range(grid.mesh))
        word = cheaper_orientation(rows, conditional_mixed_word(vectors, rows, atoms))
        return word if 16 * loss(rows, word) < len(rows) else None

    if coins is None:
        coins = SystemRandom()
    for _ in range(5):
        normal = [grid.draw(coins) for _ in vectors]
        word = cheaper_orientation(rows, rounded_word(vectors, normal))
        if 16 * loss(rows, word) < len(rows):
            return word
    return None


def check():
    from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native

    rows = ((-1, -4, -5), (2, -3, -6), (-1, 2, 3), (-4, -5, 6),
            (1, 3, 4), (-2, 5, 6), (-1, -2, 5), (-3, -4, -6),
            (1, -3, -5), (2, 4, -6))
    colors = ((2, 0), (2, 1), (1, 0), (0, 2), (2, 1), (0, 1))
    assert all(len({colors[abs(v)-1][v < 0] for v in row}) == 3 for row in rows)
    majority = {}
    for site in range(1, 7):
        positive = sum(row.count(site) for row in rows)
        negative = sum(row.count(-site) for row in rows)
        assert positive + negative == 5
        majority[site] = int(positive > negative)
    assert loss(rows, majority) == 2
    assert loss(rows, {v: 1-b for v, b in majority.items()}) == 3
    for phases in product(range(3), repeat=6):
        def adjusted(v):
            sign = int(v < 0) ^ (1 - majority[abs(v)])
            return (phases[abs(v)-1] - sign) % 3
        assert any(len({adjusted(v) for v in row}) != 3 for row in rows)
    for order in permutations(range(3)):
        word = {i: int(order[a] > order[b]) for i, (a, b) in enumerate(colors, 1)}
        assert loss(rows, word) == loss(rows, {v: 1-b for v, b in word.items()}) == 0

    low, high = tri_bad_interval(6)
    assert 0 < low <= high < Fraction(88, 1000)
    word = passing_word(rows, coins=Random(1))
    assert tuple(word[i] for i in range(1, 7)) == (1, 1, 0, 0, 1, 1)
    for answer in (word, {v: 1-b for v, b in word.items()}):
        assert loss(rows, answer) == 0
        for decorated, expected in ((False, 190), (True, 250)):
            _, count, score, digest = complete_native(rows, answer, decorated)
            assert (count, score) == (expected, 0)
            print(count, score, digest)


if __name__ == "__main__":
    check()
