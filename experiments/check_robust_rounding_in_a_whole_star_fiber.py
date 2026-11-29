"""Check the numerical bound and an imperfect regular fiber where sequential flag choices fail."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import numpy as np

from check_one_exterior_parity_per_lifted_pivot import round_robin
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from one_exterior_parity_per_lifted_pivot import StarChecks
from robust_rounding_in_a_whole_star_fiber import BinaryGram, merged_pivots, native_robust_word
from rounding_imperfect_whole_star_fibers import BinaryFiber, basis_profile


def four_groups(repeats):
    groups = [tuple(range(1+31*i, 32+31*i)) for i in range(4)]
    stars = []
    flipped = None
    for x, y in product(range(2), range(2, 4)):
        for i in range(31):
            for j in (i, (i+1)%31):
                for copy in range(repeats):
                    active = [v for pair in round_robin(i, groups[x]) for v in pair]
                    passive = [(1 if x else -1)*v for pair in round_robin(j, groups[y]) for v in pair]
                    passive[-1] *= -1
                    if (x, y, i, j, copy) == (0, 2, 0, 0, 0):
                        flipped = active[0]
                        active[0], active[1] = -active[0], -active[1]
                    star = active + passive
                    stars.extend((star, [-v for v in star]))
    return ordinary_rows(list(enumerate(stars))), groups, flipped


def verify_gram(program, factor):
    gram = factor @ factor.T
    entries = gram[program.left, program.right]
    assert max(abs(np.diag(gram)-1)) < 1e-9
    assert min(0.25+program.rows @ entries) >= -1e-10
    assert 0.25+program.mean_gradient @ entries <= program.tau**2 + 1/(100*160**2)+1e-11


def weighted_cases():
    rng = np.random.default_rng(52016)
    scores = []
    for a, b in product((-1, 1), repeat=2):
        weights = {(i*a, j*b*2): (1 if i == j == -1 else 10000) for i, j in product((-1, 1), repeat=2)}
        program = BinaryGram(weights, 60000)
        factor = program.fit()
        assert factor is not None
        verify_gram(program, factor)
        for _ in range(128):
            bits = program.draw(factor, rng)
            loss = sum(w for (p, f), w in weights.items()
                       if bits[abs(p)] == int(p < 0) and bits[abs(f)] == int(f < 0))
            scores.append(loss)
    assert max(scores) == 1
    return len(scores), max(scores)


def originals():
    rows, groups, flipped = four_groups(2)
    checks = StarChecks(rows)
    center, basis = basis_profile(checks)
    fiber = BinaryFiber(checks, center)
    assert len(basis) == 120 and len(checks.model.sites) == 4
    assert set(Counter(v for _, a, b in rows for v in (a, b)).values()) == {240}
    assert checks.perfect_word(checks.errors(center)) is None
    prices = []
    for bits in product((0, 1), repeat=4):
        word, cost = fiber.from_flags(dict(zip(sorted(fiber.neighbors), bits)))
        assert literal_score(rows, word) == cost
        prices.append(cost)
    k = min(prices)
    b, s = len(fiber.clauses), len(rows)
    assert k == 1 and 25600*b*k <= s*s
    outside = {v: int(i == 1) for i, sites in enumerate(groups) for v in sites}
    outside[flipped] ^= 1
    assert literal_score(rows, optimal_word(rows, outside)) == 0
    _, greedy, mean = fiber.round_flags()
    assert 32*greedy >= 3*s and mean == Fraction(sum(prices), len(prices))
    weights = merged_pivots(fiber)
    program = BinaryGram(weights, s)
    factor = program.fit()
    assert factor is not None
    verify_gram(program, factor)
    rng = np.random.default_rng(47703)
    rounded = []
    for _ in range(128):
        bits = program.draw(factor, rng)
        flags = {f: bits[f] for f in fiber.neighbors}
        word, cost = fiber.from_flags(flags)
        assert cost == literal_score(rows, word)
        rounded.append(cost)
    assert sum(32*c < 3*s for c in rounded) >= 64
    return s, b, k, greedy, len(program.names), min(rounded), max(rounded), rounded.count(1)


def hidden():
    rows, _, _ = four_groups(2)
    rng = Random(49078)
    gaussian = np.random.default_rng(67211)
    output = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, _ = transformed([row for block in blocks for row in block], rng)
        del blocks
        word, cost, draws = native_robust_word(received, gaussian, trials=5)
        assert draws == 5 and cost == literal_score(received, word) and 32*cost < 3*len(rows)
        output.append((len(received), cost, draws))
    return output


if __name__ == "__main__":
    print("Weighted Gaussian assignments and maximum raw cost", weighted_cases())
    print("Original and binary rows, optimum, greedy loss, SDP names and rounded costs", originals())
    print("Hidden microscopic rows, verified costs and Gaussian trials", hidden())
