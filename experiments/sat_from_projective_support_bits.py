"""SAT reduction to an average-correct bit reporting a nonzero projective score."""

from math import isqrt

from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


def decide_core_from_support_bits(core, names, join, evaluate, rng):
    """The connected proper core has maximum occurrence eight and one spare join occurrence."""
    total = (names + 16) ** 3
    prime = 32 * (names + 16) + 1
    while any(prime % divisor == 0 for divisor in range(3, isqrt(prime) + 1, 2)):
        prime += 2
    printed = ternary_padded_formula(core, names, total, join)
    points = tuple((1, value) for value in range(prime)) + ((0, 1),)

    # Bounded random-bit cost. The joint deviation from uniform is at most 1/1024.
    count = len(points)
    bits = (count - 1).bit_length() + (1024 * total - 1).bit_length()
    votes = 0
    for _ in range(65):
        weights = [points[rng.getrandbits(bits) % count] for _ in range(total)]
        votes += bool(evaluate(prime, printed, weights))
    return votes >= 33


def decide_from_support_bits(rows, sites, evaluate, rng):
    """Input is proper 3-CNF with explicit named bits; the evaluator returns one bit."""
    if sites == 0:
        if rows:
            raise ValueError("a nonempty proper ternary formula must have named bits")
        return True
    core, names, join = bounded_occurrence_core(rows, sites)
    return decide_core_from_support_bits(core, names, join, evaluate, rng)
