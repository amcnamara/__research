"""Passive SAT tests using the known fallback and fresh numerical comparisons on the padded source."""

from fractions import Fraction
from math import ceil

from sound_difference_certificates_for_related_gibbs_queries import padded_source


def checksum(matrix, word, signs, offset):
    return (offset+sum(sign*((row & word).bit_count() % 2)
                       for row, sign in zip(matrix, signs, strict=True))) % 3


def singleton_difference(width):
    return (1-Fraction(1, 4**width))/3


def fallback_statistics(source, width, compare, trials, rng):
    """The comparator receives both affine records on the same source, including their public data."""
    if width < 1 or trials < 1:
        raise ValueError("positive measurement width and batch size required")
    columns = source.variables+1
    fallback = source.fallback | (1 << source.variables)
    matches = signed = 0
    for _ in range(trials):
        first = tuple(rng.getrandbits(columns) for _ in range(width))
        t, a = rng.getrandbits(columns), rng.getrandbits(width)
        second = tuple(row ^ (t if a >> j & 1 else 0) for j, row in enumerate(first))
        signs = tuple(1+rng.randrange(2) for _ in range(width))
        b = rng.randrange(3)
        truth_on_fallback = checksum(first, fallback, signs, b) != checksum(second, fallback, signs, b)
        result = compare(first, second, signs, b, a, t)
        matches += result == truth_on_fallback
        if width == 1 and a:
            signed += (1 if truth_on_fallback else -1)*result
    return Fraction(matches, trials), Fraction(signed, trials)


def decide_sat(clauses, variables, width, make_comparator, signal, failure, rng, *, stationary=False):
    """Run the accuracy test or the one-parity contrast test, including independent label comparisons."""
    signal, failure = Fraction(signal), Fraction(failure)
    if width < 1 or not 0 < signal <= 1 or not 0 < failure < 1:
        raise ValueError("invalid test parameters")
    if stationary and width != 1:
        raise ValueError("the stationary-channel test uses one measured parity")
    if not stationary and signal > singleton_difference(width)/2:
        raise ValueError("the requested accuracy exceeds one")
    pad = 1
    if stationary:
        while Fraction(1, 4**(pad+2)) > signal/16:
            pad += 1
    else:
        while Fraction(6, 1 << pad) > signal/2:
            pad += 1
    log_bound = ceil(2/failure).bit_length()
    trials = ceil((512 if stationary else 2)*log_bound/signal**2)
    source = padded_source(clauses, variables, pad)
    comparator = make_comparator(source)
    accuracy, contrast = fallback_statistics(source, width, comparator, trials, rng)
    if stationary:
        return abs(contrast) < signal/8
    return accuracy < 1-singleton_difference(width)/2
