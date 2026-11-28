"""Finite controls for the Shannon cost of choosing a terminal law before a block."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


TRIPLES = tuple(product(range(2), repeat=3))
PRECISION = 10**18


def sqrt_bounds(value):
    """Enclose a square root between adjacent rational grid points."""
    scaled = value * PRECISION**2
    floor = isqrt(scaled.numerator // scaled.denominator)
    lower = F(floor, PRECISION)
    upper = lower if lower**2 == value else F(floor + 1, PRECISION)
    return lower, upper


def noisy_block(word, error):
    return sum(prod(error if bit != phase else 1 - error for bit in word)
               for phase in range(2)) / 2


def packet_control():
    # Each forbidden input/output triple gives one guard gate and a tail clause.
    rows = [(1 ^ x ^ y, x, y) for x, y in product(range(2), repeat=2)]
    for penalty in (F(1, 3), F(1, 8), F(1, 128)):
        weights = {}
        for x, y, out in product(range(2), repeat=3):
            weight = F(0)
            for gates in product(range(2), repeat=4):
                cost = 0
                for (bad_out, bad_x, bad_y), gate in zip(rows, gates):
                    cost += gate != int(out == bad_out)
                    cost += gate == 1 and x == bad_x and y == bad_y
                weight += penalty**cost
            expected = (1 + penalty)**3
            expected *= (1 + penalty**2) if out == x ^ y else 2 * penalty
            assert weight == expected
            weights[x, y, out] = weight

        error = 2 * penalty / (1 + penalty)**2
        raw = {}
        for left, right in product(TRIPLES, repeat=2):
            raw[left, right] = sum(
                prod(weights[a, b, bit] for bit in left)
                * prod(weights[b, c, bit] for bit in right)
                for a, b, c in product(range(2), repeat=3)
            )
        total = sum(raw.values())
        assert total == 8 * (1 + penalty)**30
        for (left, right), value in raw.items():
            assert value / total == noisy_block(left, error) * noisy_block(right, error)
    return 24, 3 * len(TRIPLES)**2


def choices(labels, words):
    # Conditional weights change with both the past controls and public bits.
    parity = (sum(labels) + sum(bit for word in words for bit in word)) % 2
    if not words or words[-1] == (0, 0, 0):
        return F(1), F(0), F(0)
    options = (F(1, 2), F(1, 4), F(1, 4)) if parity == 0 else (F(1, 2), F(1, 2), F(0))
    shift = (len(labels) + parity) % 3
    return options[shift:] + options[:shift]


def kernel(label, words):
    previous = words[-1][-1] if words else 0
    if label == 0:
        return {word: F(1, 8) for word in TRIPLES}
    if label == 1:
        # A feasible terminal kernel: an equality pair and an independent bit.
        return {word: F(int(word[0] == (word[1] ^ previous)), 4) for word in TRIPLES}
    return {word: F(int(word == (previous,) * 3)) for word in TRIPLES}


def control_traces():
    depth = 3
    traces = []
    expected_cost = F(0)

    def visit(labels, words, action_probability, output_probability, information):
        nonlocal expected_cost
        if len(words) == depth:
            traces.append((words, action_probability, output_probability, information))
            return
        action_weights = choices(labels, words)
        assert sum(action_weights) == 1
        for label, weight in enumerate(action_weights):
            if not weight:
                continue
            bits = {F(1): 0, F(1, 2): 1, F(1, 4): 2}[weight]
            expected_cost += action_probability * output_probability * weight * bits
            outcomes = kernel(label, words)
            assert sum(outcomes.values()) == 1
            for word, prob in outcomes.items():
                if prob:
                    visit(labels + (label,), words + (word,), action_probability * weight,
                          output_probability * prob, information + bits)

    visit((), (), F(1), F(1), 0)
    assert sum(a * t for _, a, t, _ in traces) == 1
    assert expected_cost == sum(a * t * bits for _, a, t, bits in traces)
    assert all(a == F(1, 2**bits) for _, a, _, bits in traces)
    return traces, expected_cost


def truncation_control():
    traces, expected_cost = control_traces()
    uniform_words = tuple(product(TRIPLES, repeat=3))
    for error in (F(0), F(1, 128)):
        block = {word: noisy_block(word, error) for word in TRIPLES}
        reference = {words: prod(block[w] for w in words) for words in uniform_words}
        assert sum(reference.values()) == 1
        # Certify the contraction separately on every kernel used in the recursion.
        limit = F(6, 7)
        for prefix, label in product(((), ((0, 0, 1),)), range(3)):
            law = kernel(label, prefix)
            assert sum(sqrt_bounds(block[w] * law[w])[1] for w in TRIPLES) < limit
        weighted_upper = sum(a * sqrt_bounds(reference[words] * t)[1]
                             for words, a, t, _ in traces)
        assert weighted_upper <= limit**3
        for threshold in range(7):
            kept = defaultdict(F)
            squared_actions = defaultdict(F)
            for words, a, t, bits in traces:
                if bits <= threshold:
                    kept[words] += a * t
                    squared_actions[words] += a**2 * t
            removed = 1 - sum(kept.values())
            assert removed * threshold <= expected_cost
            if threshold == 0:
                assert 0 < removed < 1
            for words in uniform_words:
                assert kept[words] <= 2**threshold * squared_actions[words]
            affinity = sum(sqrt_bounds(reference[w] * kept[w])[1] for w in uniform_words)
            assert affinity**2 <= 2**threshold * limit**6
    return len(traces), expected_cost


def attainable_and_constants():
    for blocks in range(1, 9):
        for moment in (1, 2, 3, 16, 2**blocks):
            s = F(1, moment)
            target = F(1, 2**blocks)
            assert 2**blocks * target**2 / (s * target) == moment
    assert F(12, 17) < F(17, 20)**2
    assert 3 * F(1, 2**94) < F(1, 140)**2
    assert F(17, 20) + F(1, 140) == F(6, 7)
    assert F(7, 6)**5 > 2
    # (1+u)^m <= 1/(1-mu) by expanding and summing the geometric series.
    assert 128 * 828 * F(1, 2**95) < F(1, 2)
    assert F(1, 5) - F(1, 16) - F(1, 128) > F(1, 8)
    assert F(1, 2) - F(1, 128) > F(1, 8)


if __name__ == "__main__":
    packets, words = packet_control()
    traces, entropy = truncation_control()
    attainable_and_constants()
    print(f"Verified {packets} packet weights and {words} normalized path output weights.")
    print(f"Verified {traces} positive labelled traces with expected information {entropy} bits.")
    print("Verified two reference laws at seven truncations, 40 rare controls and the physical exponent.")
