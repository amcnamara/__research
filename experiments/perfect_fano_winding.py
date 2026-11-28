"""Exact boundary draws from the rounded two-defect chain on a certified native Fano model."""

from fractions import Fraction
from itertools import combinations
from math import lcm

from passive_packet_perfect_sample import weighted_index


def integer_weights(weights):
    weights = tuple(map(Fraction, weights))
    denominator = lcm(*(value.denominator for value in weights))
    return [value.numerator*(denominator//value.denominator) for value in weights]


def exact_choice(options, weights, rng):
    return options[weighted_index(integer_weights(weights), rng)]


def half_words(law):
    m = len(law.sites)
    flips = [(1 << (2*i+1)) | (1 << (2*j+1)) for i, j in combinations(range(m), 2)]
    for word in range(1 << m):
        base = law.coherent_mask(word)
        yield base
        for pair in flips:
            yield base ^ pair


def grid_row(law, state, width, index_counts):
    """Integer multiplicities of the existing HalfEdgeSampler.step, with randomness padded."""
    grid = 1 << width
    row = {}
    for i, j in combinations(range(len(index_counts)), 2):
        candidate = state ^ (1 << i) ^ (1 << j)
        if law.defects(candidate) <= 2:
            prob = law.acceptance(state, candidate)
            accepted = (prob.numerator*grid+prob.denominator-1)//prob.denominator
            row[candidate] = 2*index_counts[i]*index_counts[j]*accepted
    row[state] = grid**3-sum(row.values())
    return row


def coherent_endpoint_counts(law, steps, width):
    """Unnormalized coherent endpoint counts after one finite grid trajectory from zero."""
    n = 2*len(law.sites)
    grid = 1 << width
    boundaries = [(j*grid+n-1)//n for j in range(n+1)]
    index_counts = [b-a for a, b in zip(boundaries, boundaries[1:])]
    moves = {state: grid_row(law, state, width, index_counts) for state in half_words(law)}
    counts = {0: 1}
    for _ in range(steps):
        following = {}
        for state, count in counts.items():
            for candidate, multiplier in moves[state].items():
                if multiplier:
                    following[candidate] = following.get(candidate, 0)+count*multiplier
        counts = following
    return [counts.get(law.coherent_mask(word), 0) for word in range(1 << len(law.sites))]


def correction_weights(law, endpoint, rare_bits):
    targets = integer_weights(law.weight(law.coherent_mask(word)) for word in range(len(endpoint)))
    scale, count, partition = 1 << rare_bits, sum(endpoint), sum(targets)
    weights = [scale*value*count-(scale-1)*observed*partition for value, observed in zip(targets, endpoint)]
    if min(weights) < 0 or sum(weights) == 0:
        raise ValueError("the finite-horizon law exceeds its certified correction envelope")
    return weights


def corrected_boundary(law, steps, width, rare_bits, rng):
    if not rng.getrandbits(rare_bits):
        counts = coherent_endpoint_counts(law, steps, width)
        word = weighted_index(correction_weights(law, counts, rare_bits), rng)
        return law.decode(law.coherent_mask(word))
    while True:
        state = 0
        for _ in range(steps):
            state = law.step(state, width, rng)
        if not law.defects(state):
            return law.decode(state)


def exact_boundary(law, rng):
    m = len(law.sites)
    if m <= 10:
        states = [law.coherent_mask(word) for word in range(1 << m)]
        return law.decode(exact_choice(states, [law.weight(state) for state in states], rng))
    rare_bits = m+4
    _, steps, _, width = law.schedule(Fraction(1, 1 << (rare_bits+3)))
    return corrected_boundary(law, steps, width, rare_bits, rng)
