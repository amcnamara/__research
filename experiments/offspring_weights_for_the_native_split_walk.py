"""Positive drift and spatially dilute marginal weights on the two printed core lanes."""

from collections import Counter
from functools import cache

from split_core_transmission_first_visits import fiber_kernel


SCALE = 1 << 40
STATES = tuple((width, lane, mask) for width in (7, 6) for lane in range(2)
               for mask in range(1, 1 << width))
INDEX = {state: i for i, state in enumerate(STATES)}


def arc_ports(width, lane):
    """Pairs of donor outlet and opposite-shore inlet, in four-matching printer order."""
    return ((1, lane), (2, 2 + lane)) if width == 7 else ((4, 3 + lane), (5, 5 + lane))


@cache
def matrix(offspring_percent):
    """100(16I + G + rE), with r the indicated fraction of the two child gains.

    Each individual marked choice is one rate unit, one third of a native clock unit.
    """
    if not 0 <= offspring_percent <= 100:
        raise ValueError("expected an offspring percentage from 0 to 100")
    kernels = {7: fiber_kernel(7, (1, 2), (0,)), 6: fiber_kernel(6, (4, 5), ())}
    result = []
    for index, (width, lane, mask) in enumerate(STATES):
        transitions = kernels[width][mask]
        row = Counter({index: 100 * (16 - sum(transitions.values()))})
        for new, rate in transitions.items():
            if new:
                row[INDEX[width, lane, new]] += 100 * rate
        for outlet, inlet in arc_ports(width, lane):
            if mask >> outlet & 1:
                for child in (0, 1):
                    row[INDEX[13 - width, child, 1 << inlet]] += offspring_percent
        result.append(tuple(row.items()))
    return tuple(result)


def multiply(rows, vector):
    return [sum(c * vector[j] for j, c in row) for row in rows]


def transpose(rows):
    result = [[] for _ in rows]
    for i, row in enumerate(rows):
        for j, value in row:
            result[j].append((i, value))
    return tuple(map(tuple, result))


@cache
def weights(offspring_percent, *, left=False):
    """Integer proposals for certificates. The inequalities are checked after rounding."""
    rows = matrix(offspring_percent)
    if left:
        rows = transpose(rows)
        vector = [int(mask.bit_count() == 1 and bool(mask & (120 if width == 7 else 15)))
                  for width, _, mask in STATES]
    else:
        vector = [mask.bit_count() for _, _, mask in STATES]
    for _ in range(1024):
        updated = multiply(rows, vector)
        top = max(updated)
        vector = [v * SCALE // top for v in updated]
    return tuple(vector)


def value(vector, width, lane, mask):
    return vector[INDEX[width, lane, mask]] if mask else 0


def active_weight(topology, local_words, vector):
    total = 0
    for width, local in zip(topology.width, local_words):
        limit = (1 << width) - 1
        total += sum(value(vector, width, lane, (local >> (lane * width)) & limit) for lane in (0, 1))
    return total


def shields(topology, local_words):
    result = [0, 0]
    for site, outgoing in enumerate(topology.outgoing):
        for tail, dest, slot in outgoing:
            w = topology.width[dest]
            if local_words[site] >> tail & 1 and local_words[dest] & ((1 << slot) | (1 << (slot + w))):
                result[int(site >= topology.k)] += 1
    return tuple(result)
