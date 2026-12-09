"""Exact terminal-bit diagnostics for uniform prefix walks on a Boolean table."""

from fractions import Fraction


def forbidden_completion(weights):
    """Return terminal labels yielding a value strictly inside the middle third."""
    if any(w < 0 for w in weights) or not (total := sum(weights)):
        raise ValueError("exit weights must be nonnegative and nonzero")
    third_site = None
    prefix = []
    mass = 0
    for i, weight in enumerate(weights):
        if 3 * weight >= 2 * total:
            return None
        if total < 3 * weight < 2 * total:
            return (i,)
        if 3 * weight == total:
            third_site = i
        if 3 * mass <= total and weight:
            prefix.append(i)
            mass += weight
    if total < 3 * mass < 2 * total:
        return tuple(prefix)
    if third_site is None:
        raise AssertionError("crossing the gap requires an atom of mass one third")
    small = next((i for i, weight in enumerate(weights) if 0 < 3 * weight < total), None)
    return None if small is None else (third_site, small)


def walsh_weights(width, phase_bits):
    """Integer exit probabilities, with denominator 2^(2*width)."""
    size = 1 << width
    if phase_bits < 0 or phase_bits.bit_length() > size:
        raise ValueError("invalid phase truth table")
    amplitude = [1 - 2 * ((phase_bits >> z) & 1) for z in range(size)]
    stride = 1
    while stride < size:
        for start in range(0, size, 2 * stride):
            for k in range(start, start + stride):
                left, right = amplitude[k], amplitude[k + stride]
                amplitude[k], amplitude[k + stride] = left + right, left - right
        stride *= 2
    weights = tuple(a * a for a in amplitude)
    assert sum(weights) == size * size
    return weights


def exit_weights(depth, width, route):
    """Sparse exact distribution before the terminal query; route returns a local truth table."""
    weights = {(): 1}
    for _ in range(depth):
        step = {}
        for prefix, mass in weights.items():
            for child, local in enumerate(walsh_weights(width, route(prefix))):
                if local:
                    step[prefix + (child,)] = mass * local
        weights = step
    return weights


def greedy_exit(depth, width, route):
    """Evaluate the per-routing criterion when the local phase truth tables are explicit."""
    word = ()
    probability = Fraction(1)
    for _ in range(depth):
        weights = walsh_weights(width, route(word))
        child = max(range(len(weights)), key=weights.__getitem__)
        probability *= Fraction(weights[child], sum(weights))
        word += (child,)
    return word, probability


def binary_reader(depth, route_bit, terminal_bit):
    """Uniform adaptive bit-query implementation; a leading one delimits the prefix."""
    vertex = 1
    for _ in range(depth):
        next_bit = route_bit(vertex, 0) ^ route_bit(vertex, 1)
        vertex = (vertex << 1) | next_bit
    return terminal_bit(vertex ^ (1 << depth))


def dot_phase(label, width, offset=0):
    return sum((offset ^ ((label & z).bit_count() & 1)) << z for z in range(1 << width))
