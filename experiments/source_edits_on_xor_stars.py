"""Clean source edit checks on a balanced chain of XOR stars."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb


def one_bit_transport(a, b, degree):
    cells = []
    for center, recovered in product(range(2), repeat=2):
        mass = (a if center else 1 - a) * (b if recovered else 1 - b)
        cost0 = center + degree * recovered
        cost1 = 1 - center + degree * (1 - recovered)
        cells.append((cost1 - cost0, mass, cost0))
    baseline = sum(mass * cost0 for _, mass, cost0 in cells)
    fair_mass = F(1, 2)
    for difference, mass, _ in sorted(cells):
        use = min(fair_mass, mass)
        baseline += use * difference
        fair_mass -= use
    return baseline


def source_word(centers, leaves, degree, count):
    leaf_outputs = 0
    for i in range(count):
        for j in range(degree):
            pos = degree * i + j
            bit = ((centers >> i) ^ (leaves >> pos)) & 1
            leaf_outputs |= bit << pos
    bridges = (centers ^ (centers >> 1)) & ((1 << (count - 1)) - 1)
    return centers, leaves, leaf_outputs, bridges


def hamming(left, right):
    return sum((a ^ b).bit_count() for a, b in zip(left, right))


def majority_case(centers, count):
    half = count // 2
    low = centers & ((1 << half) - 1)
    high = centers >> half
    maj_lo = int(2 * low.bit_count() > half)
    maj_hi = int(2 * high.bit_count() > count - half)
    boundary = high & 1
    initial = maj_lo * ((1 << half) - 1) + ((maj_hi * ((1 << (count-half)) - 1)) << half)
    return (maj_lo, maj_hi, boundary), initial


def majority_control(count, degree):
    # In each mixture component all first-half target centers live on the
    # second side, all second-half targets on the first. Their cell factors.
    half = count // 2
    cells = {}
    visited = 0
    for centers in range(1 << count):
        label, initial = majority_case(centers, count)
        cells.setdefault(label, set()).add((centers & ((1 << half) - 1), centers >> half))
        for leaves in range(1 << (degree * count)):
            target = source_word(centers, leaves, degree, count)
            before = (initial, *target[1:])
            assert hamming(before, target) <= count // 2
            # The side supplying the crossing bridge uses its local shadow
            # center and the boundary label sent before the independent draws.
            bridge = ((centers >> (half - 1)) & 1) ^ label[2]
            assert bridge == (target[3] >> (half - 1)) & 1
            visited += 1
    for words in cells.values():
        left = {x for x, _ in words}
        right = {y for _, y in words}
        assert words == set(product(left, right))
        assert F(len(words), 1 << count) / len(left) / len(right) == F(1, 1 << count)
    return visited, len(cells)


def printed_repairs(count, degree):
    half = count // 2
    internal = ((1 << (count - 1)) - 1) ^ (1 << (half - 1))
    comparisons = 0
    costs = Counter()
    for centers, initial in product(range(1 << count), repeat=2):
        # Leaf values cancel from all distances. Also enumerate nonconstant
        # leaves to verify actual private outputs and their full-word edits.
        leaf_words = (0, (1 << (degree * count)) - 1, (0x5A39 * (centers + 1)) % (1 << (degree*count)))
        for leaves in leaf_words:
            target = source_word(centers, leaves, degree, count)
            before = (initial, *target[1:])
            error = initial ^ centers
            assert hamming(before, target) == error.bit_count()
            true_initial = source_word(initial, leaves, degree, count)
            bridges = (true_initial[3] & internal) | (target[3] & ~internal)
            before = (*before[:3], bridges)
            expected = error.bit_count() + ((error ^ (error >> 1)) & internal).bit_count()
            assert hamming(before, target) == expected
            comparisons += 2
        if centers == 0:
            costs[expected] += 1
    mean = F(sum(j * m for j, m in costs.items()), 1 << count)
    var = sum(F(m, 1 << count) * (j - mean)**2 for j, m in costs.items())
    assert mean == count - 1 and var == F(count - 1, 2)
    return comparisons, costs


def output_only(count, degree):
    outputs = (degree + 1) * count - 1
    initial = source_word(1, 0x25 & ((1 << (degree * count)) - 1), degree, count)
    distance_count = Counter()
    for guess in range(1 << outputs):
        guessed = (*initial[:2], guess & ((1 << (degree * count)) - 1), guess >> (degree * count))
        distance_count[hamming(guessed, initial)] += 1
    assert all(distance_count[j] == comb(outputs, j) for j in range(outputs + 1))
    return 1 << outputs


if __name__ == "__main__":
    tests = 0
    for d in (2, 3, 5):
        for i, j in product(range(25), repeat=2):
            assert one_bit_transport(F(i, 24), F(j, 24), d) >= F(1, 2)
            tests += 1
        assert one_bit_transport(F(0), F(1, 2), d) == F(1, 2)
    words, components = majority_control(4, 3)
    comparisons = sum(printed_repairs(n, 3)[0] for n in range(2, 8))
    guesses = output_only(3, 3)
    print(f"Verified {tests:,} one-bit transport optima and all {words:,} degree-three clean source words.")
    print(f"The four-star exact sampler used {components} positive components.")
    print(f"Verified {comparisons:,} actual edit distances and all {guesses:,} output-only guesses.")
