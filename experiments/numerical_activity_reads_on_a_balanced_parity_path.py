"""Exact conditional votes on a projective path with unread generic site activities."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt

from all_pauli_pins_on_projective_graph_states import eigenbra


def balanced_sizes(prime):
    """Return the checks, core names and total explicit names at a registered prime."""
    if prime < 3 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
        raise ValueError("expected an odd prime")
    k = prime + 1
    log_two = sum(Fraction(1, j * (1 << j)) for j in range(1, k.bit_length() + 1))
    edges = int(log_two * k*k / 4)
    core = 2*edges + 1
    total = prime**3 // 32**3
    if total < core + 6 or (prime-1)**3 >= 32**3 * total:
        raise ValueError("prime too small for the registered padding")
    return edges, core, total


def direction(prime, a, b):
    """Use 0 through p-1 for slopes, p for infinity and None for zero."""
    a, b = a % prime, b % prime
    if a == 0:
        return prime if b else None
    return b * pow(a, -1, prime) % prime


def point(prime, slope):
    return (0, 1) if slope == prime else (1, slope)


@cache
def generic_directions(prime):
    return tuple(t for t in range(prime + 1) if eigenbra(prime, point(prime, t))[0] is None)


@cache
def transition(prime, state, slope):
    x, y = point(prime, state)
    a, b = point(prime, slope)
    return direction(prime, a*(x+y), b*(x-y))


def conditional_counts(prime, transcript, start=0):
    """Count final live directions. None entries denote unrevealed non-Pauli activities."""
    counts = {start: 1}
    total = 1
    for known in transcript:
        choices = generic_directions(prime) if known is None else (known,)
        if not choices:
            raise ValueError("this field has no generic directions")
        total *= len(choices)
        updated = Counter()
        for state, multiplicity in counts.items():
            for slope in choices:
                target = transition(prime, state, slope)
                if target is not None:
                    updated[target] += multiplicity
        counts = updated
    return counts, total


def conditional_support(prime, transcript):
    counts, total = conditional_counts(prime, transcript)
    # The terminal sum vanishes at slope -1, in addition to earlier kills.
    return Fraction(sum(counts.values()) - counts.get(prime - 1, 0), total)
