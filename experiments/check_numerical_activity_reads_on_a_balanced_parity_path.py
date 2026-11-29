"""Check four generic updates, adaptive transcripts, and prescribed prime schedules."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import log

from check_integer_counts_from_cube_root_prime_scores import satisfied, witness_score
from numerical_activity_reads_on_a_balanced_parity_path import (
    balanced_sizes, conditional_counts, conditional_support, generic_directions, point,
)
from projective_scores_on_parity_share_paths import ensemble_counts, parity_path_rows


def check_four_generic():
    comparisons = 0
    for prime in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        k = prime + 1
        g = len(generic_directions(prime))
        for start in range(k):
            counts, total = conditional_counts(prime, [None]*4, start)
            assert total == g**4 and sum(counts.values()) == total
            for target in range(k):
                assert (2*g-k)*g**2 <= counts.get(target, 0) <= g**3
                comparisons += 1
        early, _ = conditional_counts(prime, [None]*3, 1)
        assert early.get(0, 0) == early.get(prime, 0) == 0
    return comparisons


def check_adaptive_transcripts():
    totals = []
    for prime, sites in ((7, 5), (13, 3)):
        syndrome = [1 - i % 2 for i in range((sites-1)//2)]
        rows = parity_path_rows(syndrome)
        words = [w for w in range(1 << sites) if satisfied(w, rows)]
        generic = set(generic_directions(prime))
        histograms = [defaultdict(lambda: [0, 0]) for _ in range(3)]
        for slopes in product(range(prime+1), repeat=sites):
            raw = [point(prime, slope) for slope in slopes]
            for i, bit in enumerate(syndrome):
                a, b = raw[2*i+1]
                b *= (-1)**bit
                raw[2*i+1] = ((a+b) % prime, (a-b) % prime)
            truth = witness_score(words, raw, prime) != 0
            transcript = [None if t in generic else t for t in slopes]
            choice = 0
            for level, histogram in enumerate(histograms):
                record = histogram[tuple(transcript)]
                record[0] += truth
                record[1] += 1
                unread = [i for i, t in enumerate(transcript) if t is None]
                if unread:
                    selected = unread[len(unread)//2 if level == 0 else choice % len(unread)]
                    choice = transcript[selected] = slopes[selected]
        correct = []
        for histogram in histograms:
            correct.append(0)
            for transcript, (positive, count) in histogram.items():
                assert count == len(generic) ** transcript.count(None)
                assert conditional_support(prime, transcript) == Fraction(positive, count)
                correct[-1] += max(positive, count - positive)
        assert correct == sorted(correct)
        direct_hits, _, total = ensemble_counts(prime, len(syndrome))
        assert sum(r[0] for r in histograms[0].values()) == direct_hits
        assert sum(r[1] for r in histograms[0].values()) == total
        totals.append((prime, total, sum(map(len, histograms)), correct))
    return totals


def check_schedules():
    examples = []
    for prime in (12289, 16381, 32749, 65537):
        edges, core, total = balanced_sizes(prime)
        k = prime + 1
        assert (prime-1)**3 < 32**3 * total <= prime**3
        assert core + 6 <= total and abs(4*edges/k**2 - log(2)) < 2/k
        s = 4 if prime % 4 == 1 else 2
        g = k - s - 2
        intervals = round(2*core/k) + 1
        # All intervals protected, with a count at the mean of the coordinate-pin law.
        low = (1 - 1/g)**intervals
        high = (1 - (1 - (s+2)/g)/g)**intervals
        assert 0.498 < low <= high < 0.502
        examples.append((prime, core, total, round(low, 6), round(high, 6)))
    return examples


if __name__ == "__main__":
    print("Four-site start/target counts and sharp three-site zeros", check_four_generic())
    print("Literal signed vectors, adaptive transcripts and Bayes-correct counts",
          check_adaptive_transcripts())
    print("Registered (prime, core, total, low, high) controls", check_schedules())
