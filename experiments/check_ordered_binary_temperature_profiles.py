"""Check every temperature and decreasing score profile on the repeated signed Fano source."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_paired_winding_at_native_junctions import minimum_word
from near_optimal_binary_words_on_signed_sources import source_losses, stitch_copies
from two_literal_priorities_on_ordinary_covers import priority_pairs


def fano_source():
    scopes = [tuple(1 + (i + d) % 7 for d in (0, 1, 3)) for i in range(7)]
    rows = tuple(tuple(-v if pattern >> j & 1 else v for j, v in enumerate(scope))
                 for scope in scopes for pattern, count in ((1, 5), (2, 5), (4, 5), (7, 3))
                 for _ in range(count))
    return scopes, rows


def positive_bernstein(powers):
    """Exact midpoint subdivisions proving strict positivity on the closed unit interval."""
    degree = len(powers) - 1
    initial = [sum(F(comb(i, j), comb(degree, j)) * powers[j] for j in range(i + 1))
               for i in range(degree + 1)]
    stack = [(initial, 0)]
    leaves = depth = 0
    while stack:
        coefficients, level = stack.pop()
        if min(coefficients) > 0:
            leaves += 1
            depth = max(depth, level)
            continue
        assert level < 12 and max(coefficients) > 0
        left, right = [coefficients[0]], [coefficients[-1]]
        while len(coefficients) > 1:
            coefficients = [(a + b) / 2 for a, b in zip(coefficients, coefficients[1:])]
            left.append(coefficients[0])
            right.append(coefficients[-1])
        stack.extend(((left, level + 1), (right[::-1], level + 1)))
    return leaves, depth


def exact_profiles():
    scopes, rows = fano_source()
    raw = source_losses(rows)
    best_mean, best_pass = F(35), F(0)
    seen = set()
    leaves = depth = prefixes = 0
    witness_order = (1, 2, 4, 3, 5, 6, 7)
    witness = []
    for order in permutations(range(1, 8)):
        masks = tuple(sorted(sum(1 << (v - 1) for v in pair) for pair in priority_pairs(scopes, order)))
        if order == witness_order:
            witness = [x for x in range(128) if sum(x & e != e for e in masks) <= 1]
        if masks in seen:
            continue
        seen.add(masks)
        count, total, passes = [0] * 8, [0] * 8, [0] * 8
        for x, loss in enumerate(raw):
            j = sum(x & e != e for e in masks)
            count[j] += 1
            total[j] += loss
            passes[j] += 32 * loss < 3 * len(rows)
        assert count[0] == 2 and total[0] == 33
        number, cumulative, passing = 0, 0, 0
        for c, v, p in zip(count, total, passes):
            if c:
                number += c
                cumulative += v
                passing += p
                best_mean = min(best_mean, F(cumulative, number))
                best_pass = max(best_pass, F(passing, number))
                prefixes += 1
        intervals, highest = positive_bernstein([v - 13 * c for v, c in zip(total, count)])
        leaves += intervals
        depth = max(depth, highest)
    assert len(witness) == 8 and sum(raw[x] for x in witness) == 90
    assert len(seen) == 357 and best_mean == F(45, 4) and best_pass == F(9, 16)
    return (len(seen), prefixes, leaves, depth, best_mean, best_pass), witness


def literal_and_stitch_controls(witness):
    _, base = fano_source()
    raw = source_losses(base)
    printed = 0
    for x in range(128):
        bits = {v + 1: (x >> v) & 1 for v in range(7)}
        assert direct_loss(base, bits) == raw[x]
        printed += sum(minimum_word(base, bits, dec) for dec in (False, True))
    k = 1024
    extended = base * k
    rows = stitch_copies(extended, 2)
    assert len(rows) == 2 * k * 126
    assert set(Counter(abs(v) for row in rows for v in row).values()) == {54 * k}
    rng = Random(8362)
    for _ in range(16):
        x, y = [rng.choice(witness) for _ in range(2)]
        bits = {j + 1: (x >> j) & 1 for j in range(7)}
        bits.update({j + 8: (y >> j) & 1 for j in range(7)})
        assert abs(direct_loss(rows, bits) - k * (raw[x] + raw[y])) <= 2
    assert F(13) * (1 - F(1, 32)) > F(191, 16)
    assert F(2 * k - 4, 128) > 15 and F(5, 2) ** 15 > 63 * 1024
    assert 12 * (1 - F(1, 1024)) > F(191, 16)
    assert F(3 * 126, 32) + F(1, k) + F(54, 1024) < F(190, 16)
    assert 2 * F(1, 16) ** 2 / 35 ** 2 == F(1, 156800)
    assert F(45, 4) + F(1, 2) + F(1, k) < F(3 * 126, 32)
    return printed, len(rows), len(witness)


if __name__ == "__main__":
    profiles, witness = exact_profiles()
    print("distinct projections, score sublevels, Bernstein leaves, depth and exact profile extrema",
          profiles, flush=True)
    print("literal rows, two-block signed clauses and warm sublevel words", literal_and_stitch_controls(witness))
