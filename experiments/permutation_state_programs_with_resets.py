"""Multilinear last-reset decomposition for one-hot finite state programs."""

from composed_degree_of_shared_boolean_gates import add, multiply, value
from finite_state_action_degrees import inverse
from hard_restrictions_on_native_conjunction_chains import signal_support, signed_value


def select(side, zero, one, prime):
    return add(zero, multiply(side, add(one, zero, prime, -1), prime), prime)


def initial_state(width, state):
    return [{0: 1} if j == state else {} for j in range(width)]


def completed_step(side, zero, one, prime):
    width = len(zero)
    keep_zero, keep_one = len(set(zero)) > 1, len(set(one)) > 1
    identity = tuple(range(width))
    fill_zero = zero if keep_zero else one if keep_one else identity
    fill_one = one if keep_one else fill_zero
    assert set(fill_zero) == set(fill_one) == set(identity)
    keep = select(side, {0: 1} if keep_zero else {}, {0: 1} if keep_one else {}, prime)
    reset_zero = initial_state(width, 0 if keep_zero else zero[0])
    reset_one = initial_state(width, 0 if keep_one else one[0])
    reset = [select(side, a, b, prime) for a, b in zip(reset_zero, reset_one)]
    return keep, reset, (side, inverse(fill_zero), inverse(fill_one))


def pure_suffix(vector, steps, prime):
    for side, zero, one in steps:
        vector = [select(side, vector[a], vector[b], prime) for a, b in zip(zero, one)]
    return vector


def last_reset_cells(signals, centers, instructions, output, prime, start=0):
    path = []
    while output is not None:
        father, literal, zero, one = instructions[output]
        path.append((literal, zero, one))
        output = father
    path.reverse()
    width = len(path[0][1])
    steps = [completed_step(signed_value(signals, literal, prime), zero, one, prime)
             for literal, zero, one in path]
    pure = [s[2] for s in steps]
    hypothetical = [pure_suffix(initial_state(width, start), pure, prime)]
    for i, (_, reset, _) in enumerate(steps):
        hypothetical.append(pure_suffix(reset, pure[i+1:], prime))

    suffix = {0: 1}
    cells = []
    used_centers = set()
    footprint = 0
    for i in reversed(range(len(path))):
        keep = steps[i][0]
        local = signal_support(keep)
        if local:
            used_centers.add(centers[abs(path[i][0])-1])
            footprint |= local
        following = multiply(suffix, keep, prime)
        region = add(suffix, following, prime, -1)
        if region:
            cells.append((region, hypothetical[i+1]))
        suffix = following
        if not suffix:
            break
    if suffix:
        cells.append((suffix, hypothetical[0]))
    return cells, len(used_centers), footprint


def binary_state_questions(vector, prime):
    questions = []
    for b in range((len(vector)-1).bit_length()):
        bit = {}
        for j, indicator in enumerate(vector):
            if j >> b & 1:
                bit = add(bit, indicator, prime)
        questions.append(bit)
    return questions


def decode_state(cells, footprint_word, answers, prime, width):
    """Outside the valid binary state codes use state zero."""
    for (region, _), bits in zip(cells, answers):
        if value(region, footprint_word, prime):
            state = sum(bit << j for j, bit in enumerate(bits))
            return state if state < width else 0
    raise AssertionError("the selector regions must cover the raw cube")
