"""Price single-nearest repairs at the published precision and check the public fallback."""

from fractions import Fraction
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import balanced_fallback
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import conditional_pair_cell_numbered_word


def row_price(same_projection, noise):
    total = Fraction()
    # Two entries of one fair Boolean table, followed by a fair first right bit.
    for center, second, first_right in product((0, 1), repeat=3):
        repaired = center if same_projection else second
        for switched, weight in ((0, 1 - noise), (1, noise)):
            second_right = first_right ^ (1 if not repaired else switched)
            total += weight * sum(
                not (center or (first_right ^ flip) or (second_right ^ flip))
                for flip in (0, 1)
            ) / 8
    return total


def complete_law_bounds():
    epsilon = Fraction(1, 2**25)
    limit = Fraction(45, 16)
    for noise in (Fraction(0), Fraction(1, 4), epsilon):
        assert row_price(True, noise) == 0
        assert row_price(False, noise) == (1 - noise) / 4
    upper = {}
    for u in range(4, 223):
        # At u >= 6 the u=6 collision estimate already suffices for this test.
        collision = 2 * Fraction(3, 4) ** (2 ** min(u, 6))
        distortion = (1 + epsilon)**2 / ((1 - epsilon) * (1 - 2 * collision))
        upper[u] = Fraction(15, 4) * distortion * (1 - Fraction(159, 160)**u)
    assert max(upper[u] for u in range(4, 222)) < limit < upper[222]
    return {u: float(upper[u]) for u in (4, 5, 6, 221, 222)}


def fallback_scores():
    raw = tuple(balanced_fallback(8))
    rng = Random(16504)
    results = []
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [tuple(reversed(row)) for block in blocks for row in block]
        rng.shuffle(printed)
        for repetition in (4, 221):
            word, cost = conditional_pair_cell_numbered_word(printed, repetition)
            assert word.keys() == {abs(lit) for row in printed for lit in row}
            literal = sum(not any(word[abs(lit)] ^ (lit < 0) for lit in row) for row in printed)
            assert literal == cost == 0
            results.append((len(printed), repetition, cost))
    return results


if __name__ == "__main__":
    print("Upper losses per pivot at fixed repetition", complete_law_bounds())
    print("Canonical fallback clauses, repetitions and independently counted losses", fallback_scores())
