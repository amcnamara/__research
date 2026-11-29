"""Finite controls for the withheld-address memory and signed-score bounds."""

from fractions import Fraction
from itertools import permutations, product
from math import log, log2


def bit(row, value):
    return (row & value).bit_count() % 2


def independent_layers(rows):
    buckets = {}
    layers = []
    for row in rows:
        leading = row & -row
        assert leading
        layer = buckets.get(leading, 0)
        buckets[leading] = layer + 1
        if layer == len(layers):
            layers.append([])
        layers[layer].append(row)
    return layers


def streaming_control():
    # Each bit represents the parity on a disjoint block of thirty sites.
    # Every row has sixty physical names. The duplicate tests dependent reads.
    rows = (3, 6, 12, 9, 3)
    layouts = 0
    skipped = 0
    unequal = 0
    for order in permutations(range(len(rows))):
        for target in range(1 << len(rows)):
            degree = [0] * 4
            weights = [1] * 16
            losses = [0] * 16
            partition_ratio = Fraction(1)
            accepted = 0
            for address in order:
                row = rows[address]
                sites = [j for j in range(4) if row & (1 << j)]
                if any(degree[j] == 2 for j in sites):
                    skipped += 1
                    continue
                for j in sites:
                    degree[j] += 1
                h = (target >> address) & 1
                total = sum(weights)
                missed = sum(w for x, w in enumerate(weights) if bit(row, x) != h)
                signed_score = Fraction(total - 2 * missed, total)
                unequal += signed_score != 0
                partition_ratio *= Fraction(257, 512) * (1 + Fraction(255, 257) * signed_score)
                for x in range(16):
                    if bit(row, x) == h:
                        weights[x] *= 256
                    else:
                        losses[x] += 1
                accepted += 1
            direct = sum(Fraction(1, 256**d) for d in losses) / 16
            assert direct == partition_ratio
            assert weights == [256**(accepted - d) for d in losses]
            layouts += 1
    assert skipped and unequal
    return layouts, skipped, unequal


def overlap_control():
    rows = (3, 6, 5)
    layers = independent_layers(rows)
    for layer in layers:
        # Restrict the four-block source to these three blocks.
        counts = [0] * (1 << len(layer))
        for value in range(8):
            index = sum(bit(row, value) << j for j, row in enumerate(layer))
            counts[index] += 1
        assert len(set(counts)) == 1
    # The first two parities are independent; the third is their XOR.
    # Enumerate arbitrary one-bit encoders and optimal per-address decoders.
    records = [(x, y, x ^ y) for x, y in product(range(2), repeat=2)]
    best = 0
    for messages in product(range(2), repeat=4):
        correct = 0
        for row in range(3):
            for packet in range(2):
                replies = [v[row] for i, v in enumerate(records) if messages[i] == packet]
                correct += max(replies.count(0), replies.count(1))
        best = max(best, correct)
    assert best == 9
    assert len(layers) == 2
    return Fraction(best, 12)


def budgets():
    # Natural logs in the partition estimate, bits in the memory bound.
    log_gain = 1.04 * (.9999 * log(512 / 257) - log(256) / 2_000_000) - log(2)
    yes = (1 - .0000101) * .0235 / 1.041 - .0000101
    no = (.007 + 1.041 / 59522) / (1 - 1.041 / 59522) + 1e-9
    alpha = .0225 - 2 * .002
    p = (1 + alpha) / 2
    rate = (59522 - 1.041) / 3571320 * (1 + p * log2(p) + (1-p) * log2(1-p))
    assert log_gain > .0235 and yes > .0225 and no < .00703
    assert no + .004 < .015 < yes - .004 and rate > .0000041
    return log_gain, yes, no, rate


if __name__ == "__main__":
    print("signed orders, skipped probes, nonfair accepted probes", streaming_control())
    print("best one-bit success on three overlapping rows", overlap_control())
    print("log gain, YES floor, NO ceiling, ordinary memory per site", budgets())
