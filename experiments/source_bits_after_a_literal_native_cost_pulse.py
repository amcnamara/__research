"""Source readout after a diagonal five-row cost and independent X rotations.

Angles are in radians for the numerical routines. The field accumulator also
accepts exact angle units, since it only adds or subtracts supplied values.
"""

from cmath import exp
from math import sin


def conditional_fields(printed, source_names, private_word, row_angles):
    """Compute E(source=0) minus E(source=1) at each named source qubit."""
    names = set(source_names)
    fields = dict.fromkeys(names, 0)
    for row, angle in zip(printed, row_angles, strict=True):
        source = [lit for lit in row if abs(lit) in names]
        if len(source) > 1:
            raise ValueError("a microscopic row may contain at most one source site")
        if source and all(private_word[abs(lit)] == (lit < 0)
                          for lit in row if abs(lit) not in names):
            lit = source[0]
            fields[abs(lit)] += angle if lit > 0 else -angle
    return fields


def sample_addressed_source(printed, source_names, row_angles, mixer_angle, rng):
    """Sample the old word for a |+> start and exp(+i cost), exp(-i beta X)."""
    rows = tuple(tuple(row) for row in printed)
    sources = set(source_names)
    names = {abs(lit) for row in rows for lit in row}
    if not sources <= names:
        raise ValueError("unknown source site")
    private = {v: rng.randrange(2) for v in sorted(names - sources)}
    fields = conditional_fields(rows, sources, private, row_angles)
    strength = sin(2 * mixer_angle)
    return {v: int(rng.random() < (1 + strength * sin(h)) / 2)
            for v, h in sorted(fields.items())}


def uniform_source_probabilities(source_rows, cost_angle, mixer_angle):
    """Analytical marginal probabilities of one, including repeated signed names."""
    degrees = {}
    for row in source_rows:
        for literal in row:
            counts = degrees.setdefault(abs(literal), [0, 0])
            counts[literal < 0] += 1
    phase = exp(1j * cost_angle)
    k = (1 + phase) * (3 + phase) / 8
    strength = sin(2 * mixer_angle)
    probabilities = {}
    for v, (positive, negative) in degrees.items():
        if positive == negative:
            probabilities[v] = 0.5
        else:
            factor = k ** positive * k.conjugate() ** negative
            probabilities[v] = (1 + strength * factor.imag) / 2
    return probabilities
