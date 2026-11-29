"""Integer interval certificates for the cost of fair masks on conditional physical faces."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache, reduce
from itertools import product
from math import gcd

from signed_row_covers_on_a_loose_clause_cycle import (
    LooseCover, add, amplitude_squares, eye, mul, zeros,
)


def open_cost(marks):
    """The first shared site must be covered on the right if it is marked."""
    omitted = 1
    cost = 0
    for mark in marks:
        omitted = int(not (mark & 2 or (mark & 1 and omitted)))
        cost += 1 - omitted
    return cost


@cache
def open_counts(forced):
    """Reduced coefficients of the uniform subset's open-cover probability polynomial."""
    counts = [0] * (len(forced) + 1)
    for marks in product(*[tuple(m for m in range(4) if m & h == m) for h in forced]):
        counts[open_cost(marks)] += 1
    divisor = reduce(gcd, counts)
    return tuple(c // divisor for c in counts)


@cache
def field_matrices(decorated, twist):
    model = LooseCover(decorated)
    groups = [zeros(3) for _ in range(4)]
    for (u, v, w), weight in model.fields.items():
        for previous in range(3):
            e, f = (u, previous) if twist else (u + previous, 0)
            forced = int(e != f) + 2 * int(w != 0)
            groups[forced][previous][v] += (weight * sum(amplitude_squares(4, e, f))
                                            * sum(amplitude_squares(2, w, 0)))
    assert reduce(add, groups) == model.step(twist)[2]
    divisor = reduce(gcd, (v for group in groups for row in group for v in row))
    return [[[v // divisor for v in row] for row in group] for group in groups]


def block_weights(decorated, twists):
    groups = defaultdict(lambda: zeros(3))
    for forced in product(range(4), repeat=len(twists)):
        weights = reduce(mul, (field_matrices(decorated, t)[h] for t, h in zip(twists, forced)))
        counts = open_counts(forced)
        groups[counts] = add(groups[counts], weights)
    for counts in groups:
        last = max(i for i, c in enumerate(counts) if c)
        assert min(counts[:last+1]) > 0
        assert all(b*b >= a*c for a, b, c in zip(counts, counts[1:], counts[2:]))
    return groups


WEIGHT_UNIT = 1 << 640
VALUE_UNIT = 1 << 48


def ceil_div(num, den):
    return -(-num // den)


@cache
def tilted_bounds(counts, z):
    """Outward integer roundings of g(z)^(-2) and an upper bound for z g'(z)/g(z)."""
    a, b = z.as_integer_ratio()
    degree = len(counts) - 1
    terms = [c * a**i * b**(degree-i) for i, c in enumerate(counts)]
    mass = sum(terms)
    reciprocal = VALUE_UNIT * (sum(counts) * b**degree)**2
    return (reciprocal // mass**2, ceil_div(reciprocal, mass**2),
            ceil_div(VALUE_UNIT * sum(i*w for i, w in enumerate(terms)), mass))


def matrix_bound(groups, repetitions, bound):
    """Certify the entrywise log-derivative throughout [0,1] by dyadic subdivision."""
    normalization = max(map(max, reduce(add, groups.values())))
    weights = []
    for counts, matrix in groups.items():
        scaled = [WEIGHT_UNIT * x for row in matrix for x in row]
        weights.append((counts, [x // normalization for x in scaled],
                        [ceil_div(x, normalization) for x in scaled]))
    length = len(weights[0][0]) - 1
    size = length * repetitions
    def square(entries):
        return [entries[0:3], entries[3:6], entries[6:9]]

    def upper_ratio(a, b):
        low, high, derivative = [0]*9, [0]*9, [0]*9
        for counts, small, large in weights:
            lo, _, mu = tilted_bounds(counts, b)
            _, hi, _ = tilted_bounds(counts, a)
            for i in range(9):
                low[i] += small[i] * lo
                val = large[i] * hi
                high[i] += val
                derivative[i] += val * mu
        lower, upper, insert = map(square, (low, high, derivative))
        den, num, power = eye(3), zeros(3), eye(3)
        for _ in range(repetitions):
            num = add(mul(num, upper), mul(power, insert))
            power = mul(power, upper)
            den = mul(den, lower)
        return max(F(x, size * VALUE_UNIT * y) for row, base in zip(num, den)
                   for x, y in zip(row, base))

    stack = [(F(0), F(1))]
    verified = []
    while stack:
        a, b = stack.pop()
        upper = upper_ratio(a, b)
        if upper <= bound:
            verified.append(upper)
            continue
        if b-a < F(1, 1 << 20):
            raise ArithmeticError(f"bound {bound} failed at {a}..{b} with upper {float(upper)}")
        middle = (a+b)/2
        stack.extend(((a, middle), (middle, b)))
    return len(verified), max(verified)


if __name__ == "__main__":
    for decorated, bound in [(False, F(417, 1000)), (True, F(439, 1000))]:
        groups = block_weights(decorated, (0,)*4)
        intervals, upper = matrix_bound(groups, 4, bound)
        print(f"decorated={decorated} positive reference: {len(groups)} polynomials, "
              f"{intervals} certified intervals, upper {float(upper):.9f}")
        unrestricted = F(502 if decorated else 497, 1000)
        leaves = 0
        worst = 0
        for twists in product(range(2), repeat=4):
            count, limit = matrix_bound(block_weights(decorated, twists), 1, unrestricted)
            leaves += count
            worst = max(worst, limit)
        print(f"decorated={decorated} all sixteen reference patterns: "
              f"{leaves} certified intervals, upper {float(worst):.9f}")
