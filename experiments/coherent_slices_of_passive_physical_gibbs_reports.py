"""Receiver for supplied records coherent on one fixed public mask subspace."""

from fractions import Fraction
from math import isqrt

from passive_reports_of_noisy_physical_witness_parities import coin, unique_linear_word


def slice_moments(weight_mass):
    """Mean and second moment of the signed mean of one exchangeable flip table."""
    size = len(weight_mass) - 1
    if size < 1 or size & (size - 1):
        raise ValueError("expected a flip-count distribution on a power-of-two slice")
    if min(weight_mass) < 0 or sum(weight_mass) != 1:
        raise ValueError("invalid flip-count distribution")
    means = [1 - Fraction(2 * j, size) for j in range(size + 1)]
    return tuple(sum(weight * mean**d for weight, mean in zip(weight_mass, means))
                 for d in (1, 2))


def dyadic_root(value, bits):
    """Round the public square root down at a certified dyadic precision."""
    value = Fraction(value)
    if not 0 <= value <= 1 or bits < 0:
        raise ValueError("invalid attenuation or precision")
    scale = 1 << bits
    return Fraction(isqrt((value.numerator * scale**2) // value.denominator), scale)


def hadamard_sums(bits):
    """Integer phase numerators for an explicitly supplied miniature word."""
    size = len(bits)
    if size < 1 or size & (size - 1) or any(x not in (0, 1) for x in bits):
        raise ValueError("expected one binary label per slice address")
    sums = [1 - 2*x for x in bits]
    step = 1
    while step < size:
        for start in range(0, size, 2*step):
            for j in range(start, start + step):
                x, y = sums[j], sums[j+step]
                sums[j], sums[j+step] = x+y, x-y
        step *= 2
    return sums


def sample_slope_measurement(bits, rng):
    """Simulate Hadamards on a literal finite record with its binary category label."""
    if not rng.getrandbits(1):
        return None
    position = rng.randrange(len(bits)**2)
    for index, numerator in enumerate(hadamard_sums(bits)):
        position -= numerator**2
        if position < 0:
            return index
    raise ArithmeticError("the squared Fourier amplitudes must sum to one")


def orientation_masses(bits, slope, attenuation):
    """Exact two conclusive probabilities on one literal, fixed flip table."""
    if not 0 <= attenuation <= 1 or not 0 <= slope < len(bits):
        raise ValueError("invalid filter or slope")
    numerator = sum(1 - 2*(bit ^ ((z & slope).bit_count() % 2))
                    for z, bit in enumerate(bits))
    signed_mean = Fraction(numerator, len(bits))
    return tuple((attenuation + sign*signed_mean)**2/4 for sign in (1, -1))


def sample_orientation_measurement(bits, slope, attenuation, rng):
    p_zero, p_one = orientation_masses(bits, slope, Fraction(attenuation))
    retained = p_zero + p_one
    if not coin(rng, retained):
        return None
    return coin(rng, p_one / retained)


def read_number(bits, rng):
    """Simulate a classical measured number and its remaining uniform conditional mask."""
    number = bits[rng.randrange(len(bits))]
    return number, tuple(z for z, bit in enumerate(bits) if bit == number)


def sample_mask_slope(size, support, rng):
    """Apply mask Hadamards after the number has already been measured."""
    selected = set(support)
    if not selected or len(selected) != len(support) or not all(0 <= z < size for z in selected):
        raise ValueError("expected a nonempty conditional mask")
    signs = hadamard_sums([int(z in selected) for z in range(size)])
    position = rng.randrange(size * len(selected))
    for d, phase_sum in enumerate(signs):
        numerator = ((size if d == 0 else 0) - phase_sum) // 2
        position -= numerator**2
        if position < 0:
            return d
    raise ArithmeticError("the conditional mask has unit norm")


def measured_orientation_masses(size, support, number, slope, attenuation):
    """Simulate the two Fourier-mode filter on the conditional mask and classical number."""
    if not support or number not in (0, 1) or not 0 <= slope < size or not 0 <= attenuation <= 1:
        raise ValueError("invalid measured mask or filter")
    count = len(support)
    signed = (-1)**number * sum((-1)**((z & slope).bit_count() % 2) for z in support)
    # The two shifted modes have the same outcome masses. For slope zero they coincide.
    denominator = (2 if slope else 4) * size * count
    return tuple((Fraction(attenuation)*count + sign*signed)**2/denominator for sign in (1, -1))


def recover_word(n, k, read_slope, read_equation, verify, *, rounds, draws_per_round, slack=4):
    """Use one fresh supplied record per measurement and check each constructed old word.

    A phase measurement returns its Fourier address or None. A measurement with
    a trial slope returns (classical quotient address, observed bit) or None.
    The low k bits name the fixed coherent subspace in the public coordinates.
    """
    if not 0 <= k <= n or min(rounds, draws_per_round, slack) < 0:
        raise ValueError("invalid mask dimensions or measurement budget")
    h = n - k
    for _ in range(rounds):
        slope = read_slope()
        if slope is None:
            continue
        if not 0 <= slope < 1 << k:
            raise ValueError("slope outside the coherent subspace")
        equations = []
        if h:
            for _ in range(draws_per_round):
                sample = read_equation(slope)
                if sample is None:
                    continue
                address, label = sample
                if not 0 <= address < 1 << h or label not in (0, 1):
                    raise ValueError("invalid quotient equation")
                equations.append((address, label))
                if len(equations) == h + slack:
                    break
            if len(equations) < h + slack:
                continue
        quotient = unique_linear_word(h, equations)
        if quotient is not None:
            candidate = (quotient << k) | slope
            if verify(candidate):
                return candidate
    return None

