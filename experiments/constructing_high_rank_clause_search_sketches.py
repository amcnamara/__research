"""Explicit binary sketches via short inner codes, evaluation codes and odd power checks."""

from fractions import Fraction
from itertools import combinations
from math import ceil, floor

from left_syndrome_information_for_parity_readout import binary_kernel
from relative_quotient_padding import irreducible
from witness_pencils import gf_mul


def xor_sum(words):
    value = 0
    for word in words:
        value ^= word
    return value


def inner_code(length, dimension, distance):
    if not 1 <= dimension <= length or not 1 <= distance <= length:
        raise ValueError("invalid parameters for the inner binary code")
    if distance == 1:
        return [1 << j for j in range(dimension)]
    checks = length-dimension
    columns = []
    for _ in range(length):
        forbidden = {xor_sum(group) for k in range(min(distance-2, len(columns))+1)
                     for group in combinations(columns, k)}
        choice = next((c for c in range(1 << checks) if c not in forbidden), None)
        if choice is None:
            raise ValueError("the short-code greedy condition failed")
        columns.append(choice)
    parity_rows = [sum(((c >> i) & 1) << j for j, c in enumerate(columns)) for i in range(checks)]
    return binary_kernel(parity_rows, length)[:dimension]


def concatenated_rows(bits, length, inner_distance, points, coefficients, target=None):
    """Encode a field polynomial coefficient-by-coefficient as binary basis rows."""
    if not 1 <= coefficients <= points <= 1 << bits:
        raise ValueError("invalid evaluation-code parameters")
    if target is None:
        target = bits*coefficients
    if not 0 <= target <= bits*coefficients:
        raise ValueError("too many requested rows")
    inner = inner_code(length, bits, inner_distance)
    encoded = [0]
    for row in inner:
        encoded += [old ^ row for old in encoded]
    modulus = irreducible(bits)
    powers = [1]*points
    output = []
    for _ in range(coefficients):
        for bit in range(bits):
            if len(output) == target:
                return output
            symbols = [gf_mul(1 << bit, power, modulus) for power in powers]
            output.append(sum(encoded[s] << (j*length) for j, s in enumerate(symbols)))
        powers = [gf_mul(value, j, modulus) for j, value in enumerate(powers)]
    return output


def odd_power_sketch(n, hidden):
    if not 0 <= hidden <= n or n < 1:
        raise ValueError("invalid sketch length or hidden dimension")
    bits = n.bit_length()
    count = hidden//bits
    points = list(range(1, n+1))
    modulus = irreducible(bits)
    squares = [gf_mul(x, x, modulus) for x in points]
    powers = points
    checks = []
    for _ in range(count):
        for i in range(bits):
            checks.append(sum(((v >> i) & 1) << j for j, v in enumerate(powers)))
        powers = [gf_mul(x, square, modulus) for x, square in zip(powers, squares)]
    return binary_kernel(checks, n)[:n-hidden], 2*count+1


def certified_random_radius(n, hidden):
    """Largest tested radius with binary ball volume at most 2^(hidden/2)."""
    if not 0 <= hidden <= n:
        raise ValueError("invalid hidden dimension")
    size = term = 1
    for weight in range(1, n+1):
        term = term*(n-weight+1)//weight
        if (size+term)**2 > 1 << hidden:
            return weight-1
        size += term
    return n


def fixed_rate_sketch(n, rho):
    """Return the disclosed rows, the certified word distance, and the construction used."""
    rho = Fraction(rho)
    if not 0 < rho < 1 or n < 1:
        raise ValueError("require positive length and a hidden fraction strictly between zero and one")
    theta = rho/16
    g = 0
    while (1 << g)*theta < 8:
        g += 1
    bits = n.bit_length()
    length = ceil(bits/(1-2*theta))
    inner_distance = ceil(theta*length/(4*g))
    points = n//length
    coefficients = floor((1-2*theta)*points)
    hidden = floor(rho*n)
    target = n-hidden
    if bits*coefficients < target or not coefficients:
        rows, distance = odd_power_sketch(n, hidden)
        return rows, distance, "odd powers"
    rows = concatenated_rows(bits, length, inner_distance, points, coefficients, target)
    return rows, inner_distance*(points-coefficients+1), "concatenation"
