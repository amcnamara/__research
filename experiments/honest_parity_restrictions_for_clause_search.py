"""Exact interpolation, sampling and signed Walsh laws for falsified-clause search."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import accumulate, combinations
from math import comb, lcm, prod


def interpolation_nodes(population, limit, degree):
    if not 0 <= degree <= limit < population:
        raise ValueError("the interpolation degree must fit the subset range")
    if degree == 0:
        return (0,), (Fraction(1),)
    step = limit//degree
    nodes = tuple(j*step for j in range(degree+1))
    weights = tuple(prod(Fraction(population-v, u-v) for v in nodes if v != u) for u in nodes)
    return nodes, weights


def sample_weighted(nodes, weights, rng):
    positive = [(u, w) for u, w in zip(nodes, weights) if w > 0]
    common = lcm(*(w.denominator for _, w in positive))
    ends = list(accumulate(int(w*common) for _, w in positive))
    return positive[bisect_right(ends, rng.randrange(ends[-1]))][0]


def sample_partial_solution(n, rows, signs, indices, rng):
    """Sample uniformly given independent selected binary parity rows."""
    basis = {}
    for index in indices:
        row, bit = rows[index], int(signs[index] < 0)
        while row:
            top = row.bit_length()-1
            if top not in basis:
                basis[top] = row, bit
                break
            pivot, rhs = basis[top]
            row ^= pivot
            bit ^= rhs
        else:
            raise ValueError("selected rows must be independent")
    word = rng.getrandbits(n)
    for top, (row, bit) in sorted(basis.items()):
        if ((row & word).bit_count() & 1) != bit:
            word ^= 1 << top
    return word


def small_representations(rows, signs, limit):
    result = {}
    for size in range(limit+1):
        for indices in combinations(range(len(rows)), size):
            mask, sign = 0, 1
            for i in indices:
                mask ^= rows[i]
                sign *= signs[i]
            if mask in result:
                raise ValueError("two selected families have the same boundary")
            result[mask] = (indices, sign)
    return result


def subset_moment(representations, mask, level, population, excluded=None):
    witness = representations.get(mask)
    if witness is None:
        return Fraction()
    indices, sign = witness
    if excluded in indices or len(indices) > level:
        return Fraction()
    return sign*Fraction(comb(level, len(indices)), comb(population-(excluded is not None), len(indices)))


def direct_moments(rows, signs, level, excluded=None):
    """Sum Fourier expectations on the actual solution spaces of all selected subsets."""
    choices = [j for j in range(len(rows)) if j != excluded]
    numerator = Counter()
    for indices in combinations(choices, level):
        characters = [(0, 1)]
        for i in indices:
            characters += [(a ^ rows[i], sign*signs[i]) for a, sign in characters]
        for mask, sign in characters:
            numerator[mask] += sign
    denominator = comb(len(choices), level)
    return {mask: Fraction(count, denominator) for mask, count in numerator.items() if count}


def add(left, right, scale=1):
    out = dict(left)
    for mask, item in right.items():
        out[mask] = out.get(mask, 0)+scale*item
        if not out[mask]:
            del out[mask]
    return out


def multiply(left, right):
    out = Counter()
    for a, ca in left.items():
        for b, cb in right.items():
            out[a ^ b] += ca*cb
    return {mask: value for mask, value in out.items() if value}


def failure_polynomial(row, signals):
    """Each supplied signal is the signed raw character for (-1)^physical_bit."""
    failed = {0: 1}
    for literal in row:
        mask, sign = signals[abs(literal)-1]
        factor = add({0: Fraction(1, 2)}, {mask: Fraction(sign if literal > 0 else -sign, 2)})
        failed = multiply(failed, factor)
    return failed


def phase_query_outputs(sites, signals):
    """A uniform four-address phase query followed by two Hadamards."""
    outputs = []
    for result in range(4):
        amplitude = {}
        for address, site in enumerate(sites):
            mask, sign = signals[site]
            coeff = Fraction(sign*(-1)**((address & result).bit_count() & 1), 4)
            amplitude = add(amplitude, {mask: coeff})
        outputs.append(multiply(amplitude, amplitude))
    return outputs
