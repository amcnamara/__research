"""Exact mass accounting for noisy one-batch sampling of projected pairs.

The callbacks below expose NP questions. They can implement the finite control
by enumeration. The algorithmic premise in the note supplies a bounded-error
decision circuit for each question and its description for the rare calculation.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from functools import lru_cache

from perfect_sample_from_noisy_witness_trial import majority_probability


@dataclass(frozen=True)
class Bucket:
    """The hash description belongs to the public outer tape."""

    slope: int
    target: int
    slot: int  # one based


@dataclass(frozen=True)
class Query:
    bucket: Bucket
    size: int  # 0 means that some bucket exceeds the cap
    bit: int | None = None  # None means a size query
    isolation: int | None = None


def plan(bucket, cap, width, seeds):
    """All questions for one trial, including unused size guesses."""
    queries = [Query(bucket, k) for k in range(cap + 1)]
    for k in range(bucket.slot, cap + 1):
        for seed in seeds:
            queries.extend(Query(bucket, k, bit, seed) for bit in range(width))
    return queries


def size_guess(mask, slot, cap):
    if mask & 1:  # global overflow
        return None
    k = (mask & ((1 << (cap + 1)) - 1)).bit_length() - 1
    return k if k >= slot else None


def response(answers, bucket, cap, width, blocks, verify):
    """Read a precomputed batch. Only the verifier releases a joint record."""
    def bits(start, length):
        return sum(int(bit) << i for i, bit in enumerate(answers[start:start + length]))

    assert len(answers) == cap + 1 + (cap - bucket.slot + 1) * width * blocks
    k = size_guess(bits(0, cap + 1), bucket.slot, cap)
    if k is None:
        return None
    start = cap + 1 + (k - bucket.slot) * blocks * width
    for i in range(blocks):
        code = bits(start + i * width, width)
        if verify(bucket, code):
            return code
    return None


def repeat(masses, trials):
    """Unconditional first-return masses. The missing mass includes every failure."""
    total = sum(masses.values(), Fraction())
    if trials < 1 or not 0 <= total <= 1:
        raise ValueError("invalid subdistribution or repetition count")
    if not total:
        return dict(masses)
    scale = (1 - (1 - total)**trials) / total
    return {y: scale * p for y, p in masses.items()}


def residual(support, masses, trials, bypass_bits):
    """Integer correction tickets indexed by distinct addresses, after finite trials."""
    if bypass_bits < 1 or not support or not set(masses) <= set(support):
        raise ValueError("need nonempty support, a positive reserve and verified results")
    if any(p < 0 for p in masses.values()):
        raise ValueError("negative mass")
    first = repeat(masses, trials)
    scale = 1 - Fraction(1, 1 << bypass_bits)
    normal = {y: scale * first.get(y, 0) for y in set(support)}
    z = lcm(*(p.denominator for p in normal.values()))
    size = len(normal)
    tickets = {y: z - size * int(z * p) for y, p in normal.items()}
    if min(tickets.values()) < 0:
        raise ValueError("insufficient reserve")
    rare = 1 - sum(normal.values())
    assert sum(tickets.values()) == z * size * rare
    return normal, rare, tickets


def weighted_draw(tickets, rng):
    """Exact integer rejection. The number of attempts has mean less than two."""
    total = sum(tickets.values())
    if total <= 0 or min(tickets.values()) < 0:
        raise ValueError("invalid ticket interval")
    while True:
        p = rng.getrandbits((total - 1).bit_length())
        if p < total:
            break
    for y, count in tickets.items():
        if p < count:
            return y
        p -= count
    raise AssertionError


def answer_law(queries, base_probability, copies):
    """Enumerate unamplified answer slots with amplified, independent weights."""
    return enumerate(_answers(tuple(base_probability(q) for q in queries), copies))


@lru_cache(maxsize=256)
def _answers(probabilities, copies):
    weights = [Fraction(1)]
    for probability in probabilities:
        yes = majority_probability(probability, copies)
        weights = [w * (1 - yes) for w in weights] + [w * yes for w in weights]
    return tuple(weights)


def trial_law(buckets, cap, width, seeds, copies, blocks, base_probability, verify, project):
    """Rare computation. Only the chosen size's single isolation block is expanded.

    buckets and seeds are uniform finite lists or ranges. Queries use independent
    noisy calls, including at equal seeds. project strips the two verified lifts.
    """
    output = defaultdict(Fraction)
    for bucket in buckets:
        outer = plan(bucket, cap, width, ())
        sizes = defaultdict(Fraction)
        for mask, mass in answer_law(outer, base_probability, copies):
            k = size_guess(mask, bucket.slot, cap)
            if k is not None:
                sizes[k] += mass
        for k, weight in sizes.items():
            if not weight:
                continue
            block = defaultdict(Fraction)
            for seed in seeds:
                questions = (Query(bucket, k, bit, seed) for bit in range(width))
                for code, p in answer_law(questions, base_probability, copies):
                    if p and verify(bucket, code):
                        block[project(code)] += p / len(seeds)
            for y, p in repeat(block, blocks).items():
                output[y] += weight * p / len(buckets)
    return dict(output)
