"""Uniform words on an unknown binary affine support from relative guide scores."""

from fractions import Fraction
from math import ceil, lcm

from passive_packet_perfect_sample import weighted_index


def _walsh(values):
    """In-place unnormalized Walsh transform in integer mask order."""
    width = 1
    while width < len(values):
        for start in range(0, len(values), 2 * width):
            for left in range(start, start + width):
                right = left + width
                a, b = values[left], values[right]
                values[left], values[right] = a + b, a - b
        width *= 2


def convolution_weights(weights, shots):
    """Integer masses of the XOR of an odd number of independent draws."""
    weights = [Fraction(w) for w in weights]
    size = len(weights)
    if not size or size & (size - 1) or min(weights) < 0 or not any(weights):
        raise ValueError("expected a nonnegative, nonzero table on a binary cube")
    if shots < 1 or shots % 2 == 0:
        raise ValueError("the number of draws must be positive and odd")
    denominator = lcm(*(w.denominator for w in weights))
    values = [w.numerator * (denominator // w.denominator) for w in weights]
    _walsh(values)
    powers = [x ** shots for x in values]
    _walsh(powers)
    return [x // size for x in powers]


def correction_weights(weights, shots, bits):
    """Residual masses after assigning probability 1-2^-bits to the XOR law."""
    powers = convolution_weights(weights, shots)
    size = sum(w > 0 for w in weights)
    denominator = 1 << bits
    full_mass = denominator * sum(powers)
    masses = [full_mass * (w > 0) - (denominator - 1) * size * p
              for w, p in zip(weights, powers)]
    if min(masses) < 0:
        raise ValueError("convolution exceeds the uniform envelope")
    return masses


def draw_uniform(n, bound, guide, score, rng):
    """Exact uniform draw; score is proportional to guide mass and zero off support."""
    if n < 0 or bound < 1:
        raise ValueError("expected nonnegative dimension and reverse moment bound >= 1")
    bits = 8 * n + 8
    shots = ceil(2 * bound * (n + bits + 1)) | 1
    if rng.getrandbits(bits):
        word = 0
        for _ in range(shots):
            word ^= guide(rng)
        return word
    weights = [score(x) for x in range(1 << n)]
    return weighted_index(correction_weights(weights, shots, bits), rng)
