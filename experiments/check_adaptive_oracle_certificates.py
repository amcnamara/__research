"""Replay relative certificate transcripts on finite, fully populated Boolean cubes."""

from collections import Counter
from functools import cache
from itertools import product

from certificates_for_robust_total_oracle_machines import simulate as positive_simulator


def subsets(mask):
    submask = mask
    while submask:
        yield submask
        submask = (submask - 1) & mask


def packing_oracle(labels):
    @cache
    def maximum(word, available):
        return max((1 + maximum(word, available ^ block)
                    for block in subsets(available)
                    if labels[word ^ block] != labels[word]), default=0)
    return maximum


def exhaustive_histories(labels, counts):
    full = len(labels) - 1
    words = range(len(labels))
    maximum = packing_oracle(labels)

    @cache
    def subcube(pins, values):
        return tuple(word for word in words if word & pins == values)

    @cache
    def certificates(pins, values):
        choices = []
        for ref in subcube(pins, values):
            for fresh in subsets(full ^ pins):
                enlarged = pins | fresh
                if all(labels[x] == labels[ref] for x in subcube(enlarged, ref & enlarged)):
                    choices.append((ref, fresh))
        return choices

    def visit(actual, pins, history):
        free = full ^ pins
        compatible = subcube(pins, actual & pins)
        for z in compatible:
            occupied = 0
            number = 0
            for ref, requested in history:
                if labels[ref] != labels[z]:
                    repair = (z ^ ref) & requested
                    assert repair and not (occupied & repair)
                    assert labels[z ^ repair] == labels[ref]
                    occupied |= repair
                    number += 1
            assert not (occupied & free)
            assert number + maximum(z, free) <= maximum(z, full)
            counts["compatible completions with an exact residual packing comparison"] += 1
        for i, z in enumerate(compatible):
            for w in compatible[:i]:
                if labels[w] != labels[z]:
                    assert len(history) + 2 <= maximum(z, full) + maximum(w, full)
                    counts["opposite-label pairs surviving an adaptive prefix"] += 1
        for ref, fresh in certificates(pins, actual & pins):
            if (ref ^ actual) & fresh:
                # All possible overlaps with the old pins have exactly the
                # same repair at every completion; store the maximum overlap.
                for old in (0, *subsets(pins)):
                    requested = fresh | old
                    assert all(((z ^ ref) & requested) == ((z ^ ref) & fresh)
                               for z in compatible)
                    counts["legal choices of overlap in a rejected query"] += 1
                visit(actual, pins | fresh, history + ((ref, pins | fresh),))

    for actual in words:
        for initial in (0, *subsets(full)):
            visit(actual, initial, ())


def first_zero(word, sites):
    """Alternate the output by the position of the first zero, then by default."""
    for i in range(sites):
        if not (word >> i) & 1:
            return i % 2
    return sites % 2


def sharp_batches(counts):
    for b in range(1, 6):
        sites = 2 * b - 1
        full = (1 << sites) - 1
        labels = tuple(first_zero(w, sites) for w in range(full + 1))
        maximum = packing_oracle(labels)
        assert max(maximum(w, full) for w in range(full + 1)) == b
        coefficient = sum((-1) ** (sites - w.bit_count()) * c for w, c in enumerate(labels))
        assert abs(coefficient) == 1
        for actual in range(full + 1):
            pins = 0
            for i in range(sites):
                bit = 1 << i
                ref = actual & pins
                label = labels[ref]
                assert label == i % 2
                assert all(labels[x] == label for x in range(full + 1)
                           if not ((x ^ ref) & (pins | bit)))
                assert {labels[x] for x in range(full + 1)
                        if not ((x ^ actual) & pins)} == {0, 1}
                pins |= bit
                counts["first-zero batches on actual known-ones references"] += 1
                if not ((actual ^ ref) & bit):
                    assert label == labels[actual]
                    break
            else:
                assert actual == full and pins == full
                assert labels[actual & pins] == labels[actual]
        counts["attained mixed-label caps and nonzero top coefficients"] += 1


def original_runs(counts):
    for n in range(1, 15):
        def first_change(word, forbidden):
            if word:
                return None if word & forbidden else word
            return next((frozenset([i]) for i in range(n) if i not in forbidden), None)

        answer, probes, certs = positive_simulator(bool, first_change, lambda _: False)
        assert not answer and len(probes) == len(certs) == n
        for i, (ref, changing, old) in enumerate(certs):
            assert ref == {i} and changing == ((i,),) and old == set(range(i))
        counts["sharp all-zero OR runs through the published simulator"] += 1

    def two_bits(word, forbidden):
        if word:
            return None if word & forbidden else word
        if not forbidden:
            return frozenset((0, 1))
        return None

    answer, trace, certs = positive_simulator(bool, two_bits, lambda i: i == 0)
    assert answer and trace == ((0, True), (1, False))
    assert len(certs) == 2 and not certs[1][1]
    counts["final all-positive rounds with no membership reads"] += 1


def stale_control(counts):
    # Replaying x_0=1 after observing x_0=0 remains globally sound.
    # The two reported disagreements are the very same sensitive block.
    labels = (0, 1)
    budget = packing_oracle(labels)(0, 1)
    assert budget == 1 and all(labels[x] == 1 for x in range(2) if x & 1)
    for repeats in range(2, 35):
        actual, reference, requested = 0, 1, 1
        pins = 0
        repairs = []
        for round_index in range(repeats):
            assert bool((reference ^ actual) & pins) == (round_index > 0)
            repairs.append((reference ^ actual) & requested)
            pins |= requested
        assert len(repairs) > budget and set(repairs) == {1}
        assert all(labels[actual ^ repair] == 1 for repair in repairs)
        counts["stale one-coordinate histories exceeding the true budget"] += 1


def main():
    counts = Counter()
    for outcomes, sites in ((2, 3), (3, 2)):
        for labels in product(range(outcomes), repeat=1 << sites):
            exhaustive_histories(labels, counts)
            counts["complete output tables"] += 1
    sharp_batches(counts)
    original_runs(counts)
    stale_control(counts)
    for name, value in counts.items():
        print(value, name)


if __name__ == "__main__":
    main()
