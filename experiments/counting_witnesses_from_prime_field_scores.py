"""Recover integer witness counts using prime-field scores at cube-root field order."""

from collections import Counter
from math import isqrt

from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


def padding_score(prime, weights):
    """The consecutive NAE path followed by three fixed-zero pads."""
    (a, b), (c, d) = weights[:2]
    state = (a*c % prime, a*d % prime, b*c % prime, b*d % prime)
    for zero, one in weights[2:-3]:
        a, b, c, d = state
        state = (zero*c % prime, one*(a+c) % prime, zero*(b+d) % prime, one*b % prime)
    value = sum(state) % prime
    for zero, _ in weights[-3:]:
        value = value*zero % prime
    return value


def _trim(coefficients):
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def _value(coefficients, x, prime):
    result = 0
    for coefficient in reversed(coefficients):
        result = (x*result+coefficient) % prime
    return result


def _subtract_multiple(left, right, scale, shift, prime):
    if scale and right:
        left.extend([0]*max(0, len(right)+shift-len(left)))
        for j, value in enumerate(right, shift):
            left[j] = (left[j]-scale*value) % prime
    return _trim(left)


def _division(top, bottom, prime):
    remainder = top.copy()
    quotient = [0]*max(0, len(top)-len(bottom)+1)
    inverse = pow(bottom[-1], -1, prime)
    while len(remainder) >= len(bottom):
        shift = len(remainder)-len(bottom)
        coefficient = remainder[-1]*inverse % prime
        quotient[shift] = coefficient
        _subtract_multiple(remainder, bottom, coefficient, shift, prime)
    return _trim(quotient), remainder


def decoded_constant(samples, degree, prime):
    """Unique-decode degree-d evaluations by interpolation and Euclid over a prime field."""
    samples = tuple(samples)
    length = len(samples)
    if degree < 0 or length <= degree or (length-degree-1) % 2:
        raise ValueError("sample length must equal degree + 2*error_budget + 1")
    if len({x % prime for x, _ in samples}) != length:
        raise ValueError("duplicate sampling point")
    errors = (length-degree-1)//2
    interpolant, vanishing = [], [1]
    for x, y in samples:
        scale = (_value(interpolant, x, prime)-y)*pow(_value(vanishing, x, prime), -1, prime)
        _subtract_multiple(interpolant, vanishing, scale % prime, 0, prime)
        vanishing = _subtract_multiple([0]+vanishing, vanishing, x % prime, 0, prime)

    previous, remainder = vanishing, interpolant
    previous_multiplier, multiplier = [], [1]
    while len(remainder)-1 > degree+errors:
        quotient, next_remainder = _division(previous, remainder, prime)
        updated = previous_multiplier.copy()
        for i, coefficient in enumerate(quotient):
            _subtract_multiple(updated, multiplier, coefficient, i, prime)
        previous, remainder = remainder, next_remainder
        previous_multiplier, multiplier = multiplier, updated
    if not multiplier or len(multiplier)-1 > errors:
        return None
    polynomial, residual = _division(remainder, multiplier, prime)
    if residual or len(polynomial)-1 > degree:
        return None
    if sum(_value(polynomial, x, prime) != y % prime for x, y in samples) > errors:
        return None
    return polynomial[0] if polynomial else 0


def prime_residue_from_scores(prime, core, sites, total, join, evaluate, rng):
    """Use fresh scorer calls on one connected printed source; None means decoding failed."""
    if prime < 256*(sites+1) or prime**3 < 16384*total:
        raise ValueError("field too small for certified curve decoding")
    printed = ternary_padded_formula(core, sites, total, join)
    linear = [rng.randrange(prime) for _ in range(sites)]
    quadratic = [rng.randrange(prime) for _ in range(sites)]
    samples = []
    for t in range(1, 64*(sites+1)+2):
        head = [(1, (1+t*a+t*t*b) % prime) for a, b in zip(linear, quadratic)]
        tail = []
        for _ in range(total-sites):
            index = rng.randrange(prime+1)
            tail.append((0, 1) if index == prime else (1, index))
        denominator = padding_score(prime, tail)
        value = 0
        if denominator:
            answer = evaluate(prime, printed, head+tail)
            value = answer*pow(denominator, -1, prime) % prime
        samples.append((t, value))
    return decoded_constant(samples, 2*sites, prime)


def recovery_primes(core_sites, count_bits):
    """Small ascending primes, with product strictly above the largest possible count."""
    if core_sites < 1 or not 0 <= count_bits <= core_sites:
        raise ValueError("invalid core size or count bound")
    lower = 512*(core_sites+1)
    # A central-binomial bound guarantees the stopping condition before lower².
    value = lower+1
    modulus = 1
    primes = []
    while modulus <= 1 << count_bits:
        if all(value % divisor for divisor in range(3, isqrt(value)+1, 2)):
            primes.append(value)
            modulus *= value
        value += 2
    return primes


def integer_from_residues(primes, residues):
    value, modulus = 0, 1
    for p, residue in zip(primes, residues, strict=True):
        update = (residue-value)*pow(modulus, -1, p) % p
        value += modulus*update
        modulus *= p
    return value


def count_from_prime_scores(rows, sites, evaluate, rng):
    """Count a proper ternary input using the registered prime cube-root schedule."""
    if sites == 0:
        rows = tuple(rows)
        if any(rows):
            raise ValueError("nonempty clause on zero names")
        return int(not rows)
    core, n, join = bounded_occurrence_core(rows, sites)
    primes = recovery_primes(n, sites)
    repeats = 8*(3*len(primes)).bit_length()+1
    residues = []
    for prime in primes:
        total = prime**3 // 32**3
        votes = Counter(prime_residue_from_scores(prime, core, n, total, join, evaluate, rng)
                        for _ in range(repeats))
        winner, frequency = votes.most_common(1)[0]
        if winner is None or 2*frequency <= repeats:
            return None
        residues.append(winner)
    candidate = integer_from_residues(primes, residues)
    return candidate if candidate <= 1 << sites else None
