"""Exact printed-word and gauge controls for the center-side XOR-star chain."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil

from source_edits_on_xor_stars import hamming, one_bit_transport, source_word


def targets(count):
    cut = count // 2
    return (*range(1, cut - 1, 2), *range(cut + 1, count - 1, 2))


def bit(word, index):
    return (word >> index) & 1


def parity(word, size):
    return (word ^ (word >> 1)) & ((1 << (size - 1)) - 1)


def translations(count):
    return [sum(bit(mask, i % 3) << i for i in range(count)) for mask in range(8)]


def conditional_options(word, index):
    desired = bit(word, index)
    eligible = not (bit(word, index - 1) or bit(word, index + 1))
    if not eligible:
        return [(a, desired, F(1 + (1 - a), 3)) for a in (0, 1)]
    options = []
    for a, b in product(range(2), repeat=2):
        if (a | b) == desired:
            pr_a = F(1 if a else 2, 3)
            pr_b = F(1 if b else 3, 4)
            options.append((a, b, 2 * pr_a * pr_b))
    return options


def enumerate_initial_draws(count, word, selected, leaf_values):
    target = source_word(word, leaf_values, 3, count)
    hist = Counter()
    joint = Counter()
    trials = 0
    for rows in product(*(conditional_options(word, i) for i in selected)):
        centers, recovered, bridges = 0, word, 0
        probability = F(1)
        for i, (center, guess, mass) in zip(selected, rows):
            centers |= center << i
            recovered ^= (bit(word, i) ^ guess) << i
            bridges |= center * (3 << (i - 1))
            probability *= mass
        outputs = source_word(recovered, leaf_values, 3, count)[2]
        initial = centers, leaf_values, outputs, bridges
        cost = hamming(initial, target)
        expected = ((centers ^ word).bit_count() + (bridges ^ parity(word, count)).bit_count()
                    + 3 * (recovered ^ word).bit_count())
        assert cost == expected
        if initial == source_word(centers, leaf_values, 3, count):
            assert cost == 0
        hist[cost] += probability
        cut = count // 2
        lo = (1 << cut) - 1
        # Initial bridges are deterministic functions of the tentative centers.
        # The independent fair leaf values translate private outputs bijectively.
        left = centers & lo, recovered >> cut
        right = recovered & lo, centers >> cut
        joint[left, right] += probability
        trials += 1
    assert sum(hist.values()) == 1
    return hist, joint, trials


def gauge_checks(count):
    selected = targets(count)
    mean = F(2 * count - 1, 2) - F(len(selected), 16)
    cap = ceil(mean)
    masks = translations(count)
    law = Counter()
    histograms = []
    trials = 0
    for word in range(1 << count):
        leaves = (0x29D5E9 * (word + 1)) % (1 << (3 * count))
        hist, conditional, comparisons = enumerate_initial_draws(count, word, selected, leaves)
        histograms.append(hist)
        for pair, mass in conditional.items():
            law[pair] += mass / (1 << count)
        trials += comparisons
    left, right = Counter(), Counter()
    for (u, v), mass in law.items():
        left[u] += mass
        right[v] += mass
    for u, v in product(left, right):
        assert law[u, v] == left[u] * right[v]
    total_moment = F()
    for word in range(1 << count):
        averaged = Counter()
        for mask in masks:
            for cost, mass in histograms[word ^ mask].items():
                averaged[cost] += mass / 8
        assert sum(cost * mass for cost, mass in averaged.items()) == mean
        success = sum(mass for cost, mass in averaged.items() if cost <= cap)
        assert success >= F(1, cap + 1)
        total_moment += 1 / success
    return trials, len(left) * len(right), total_moment / (1 << count)


def disjoint_read_checks(size):
    words = 1 << size
    checks = 0
    for a, own, left, right, z in product(range(words), repeat=5):
        true_differences = parity(z, size)
        guessed_differences = (right ^ (left >> 1)) & (words // 2 - 1)
        leaf_cost = sum((b ^ z).bit_count() for b in (own, left, right))
        for d in range(words // 2):
            center_site_cost = (a ^ z).bit_count() + (d ^ true_differences).bit_count()
            matched_cost = (center_site_cost + (own ^ z).bit_count()
                            + (guessed_differences ^ true_differences).bit_count())
            assert matched_cost <= center_site_cost + leaf_cost
            checks += 1
    return checks


def main():
    decoded = sum(disjoint_read_checks(size) for size in (1, 2, 3))
    grid = [one_bit_transport(F(i, 16), F(j, 16), 3)
            for i, j in product(range(17), repeat=2)]
    assert min(grid) == F(1, 2)
    comparisons = rectangles = 0
    for count in (5, 6, 7, 8, 9):
        trials, pairs, moment = gauge_checks(count)
        comparisons += trials
        rectangles += pairs
        print(f"{count} stars, clean moment {float(moment):.8f} at the rounded mean")
    large = 1024
    mean = F(2 * large - 1, 2) - F(len(targets(large)), 16)
    assert ceil(mean) == 992
    print(f"{decoded:,} disjoint-read bounds and {len(grid)} rational single-star transports.")
    print(f"{comparisons:,} conditional printed draws, {rectangles:,} product-law entries, "
          "and all 992 target-center words in the five gauge fixtures.")
    print(f"{large:,} stars have rational mean {mean} and edit cap {ceil(mean)}.")


if __name__ == "__main__":
    main()
