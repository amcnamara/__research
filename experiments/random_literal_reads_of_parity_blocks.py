"""Exact single-read likelihoods and randomized recovery of public parity blocks."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from reading_corners_on_near_parity_systems import parity, pattern, solve, trace


def matched_transcripts(groups, copies):
    """Compute the Bayes-optimal full-word guess from an adaptive transcript."""
    posterior = defaultdict(Counter)
    runs = 0
    for target in product(range(2), repeat=groups):
        for agreement in product(range(3), repeat=groups * copies):
            corners = []
            for j, bit in enumerate(target):
                for bank in range(2):
                    for copy in range(copies):
                        flip = (7 ^ (1 << agreement[j * copies + copy])) if bank == bit else 0
                        corners.append(bank ^ flip)
            _, transcript = trace(corners)
            posterior[tuple(transcript)][target] += 1
            runs += 1
    exact = Fraction(sum(max(counts.values()) for counts in posterior.values()), runs)
    assert exact == (1 - Fraction(1, 2 * 3**copies)) ** groups
    return runs


def unique_banks():
    cases = 0
    for target in (0, 1):
        for agreements in product(range(3), repeat=3):
            forbidden = []
            for corner in range(8):
                for copy in range(3):
                    replacement = corner
                    if corner == target:
                        replacement ^= 7 ^ (1 << agreements[copy])
                    forbidden.append(replacement)
            assert set(range(8)) - set(forbidden) == {target}
            assert sum(parity(f) == parity(target) for f in forbidden) == 12
            cases += 1
    return cases


def overlapping_rows():
    sites = [(0,1,2), (0,3,4), (1,4,5), (2,3,5), (0,1,5)]
    rhs = [0, 1, 0, 1, 1]
    masks = [sum(1 << v for v in row) for row in sites]
    rng = Random(12386)
    recovered = 0
    missed = 0
    for word in range(64):
        for copies in (1, 2, 5):
            detected = {}
            raw = []
            for i, row in enumerate(sites):
                local = pattern(word, row)
                for p in range(8):
                    if parity(p) == rhs[i]:
                        continue
                    for _ in range(copies):
                        actual = p
                        if p == local:
                            actual ^= 7 ^ (1 << rng.randrange(3))
                        raw.append((row, actual))
                        if ((actual ^ p) >> rng.randrange(3)) & 1:
                            detected[i] = p
            expected = {i for i, mask in enumerate(masks) if parity(mask & word) != rhs[i]}
            assert detected.keys() <= expected
            if detected.keys() != expected:
                missed += 1
                continue
            equations = [(mask, rhs[i] ^ (i in detected)) for i, mask in enumerate(masks)]
            for i, p in detected.items():
                equations.extend((1 << v, (p >> k) & 1) for k, v in enumerate(sites[i]))
            result = solve(6, equations)
            assert all(pattern(result, row) != f for row, f in raw)
            recovered += 1
    assert missed > 0 and recovered > 0
    return recovered, missed


if __name__ == "__main__":
    transcripts = sum(matched_transcripts(r, s) for r, s in ((1,1), (3,1), (2,2), (1,4)))
    recovered, missed = overlapping_rows()
    print(f"{transcripts} adaptive transcripts, {unique_banks()} unique-word banks, "
          f"{recovered} exact reconstructions and {missed} incomplete detection trials")
