"""Exact selection from capped independent type reports and a freely available last type."""

from collections import deque
from fractions import Fraction
from math import gcd, lcm
from random import SystemRandom

from passive_packet_perfect_sample import weighted_index
from perfect_fano_winding import integer_weights


def observed_mask_masses(guide, cap):
    """Positive masses of observed nondefault-type masks after cap independent draws."""
    guide = tuple(map(Fraction, guide))
    if not guide or min(guide) < 0 or sum(guide) != 1:
        raise ValueError("guide must be a nonempty probability law")
    if type(cap) is not int or cap < 0:
        raise ValueError("cap must be a nonnegative integer")
    weights = integer_weights(guide)
    # Omit inaccessible types internally, keeping the caller's bit positions.
    sites = [i for i, w in enumerate(weights[:-1]) if w]
    size = 1 << len(sites)
    totals = [weights[-1]] * size
    masks = [0] * size
    for m in range(1, size):
        bit = m & -m
        label = sites[bit.bit_length()-1]
        totals[m] = totals[m ^ bit] + weights[label]
        masks[m] = masks[m ^ bit] | (1 << label)

    # totals[m]**cap counts all tapes whose mask is a subset of m. Boolean
    # Möbius inversion gives the individual mask counts, also for cap zero.
    counts = [total**cap for total in totals]
    for j in range(len(sites)):
        step = 1 << j
        for start in range(0, size, 2*step):
            for m in range(start+step, start+2*step):
                counts[m] -= counts[m-step]
    denominator = sum(weights)**cap
    return {mask: Fraction(n, denominator) for mask, n in zip(masks, counts) if n}


def _allocate(masses, desired):
    """Transport unconditional mask masses to eligible labels by exact residual flow."""
    scale = lcm(*(x.denominator for x in (*masses.values(), *desired)))
    labels = len(desired)
    masks = list(masses)
    source = labels + len(masks)
    sink = source + 1
    residual = [{} for _ in range(sink+1)]

    def connect(u, v, capacity):
        residual[u][v] = capacity
        residual[v][u] = 0

    for j, mask in enumerate(masks, start=labels):
        supply = int(scale * masses[mask])
        connect(source, j, supply)
        for i, demand in enumerate(desired):
            if demand and (i == labels-1 or (mask >> i) & 1):
                connect(j, i, supply)
    for i, demand in enumerate(desired):
        connect(i, sink, int(scale * demand))

    sent = 0
    while sent < scale:
        parent = {source: source}
        pending = deque([source])
        while pending and sink not in parent:
            u = pending.popleft()
            for v, cap in residual[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    pending.append(v)
        if sink not in parent:
            raise ValueError("desired law is infeasible at this observation cap")
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount
        sent += amount
    return {mask: tuple(Fraction(residual[i].get(j, 0), scale) for i in range(labels))
            for j, mask in enumerate(masks, start=labels)}


class ObservationSelector:
    """A report law realized by observed labels or the free label len(guide)-1.

    mask_masses[mask] is the unconditional mass of exactly those nonfree types
    being observed. flow[mask][i] is the joint mass of that mask and reported
    label i. All public masses are exact fractions.
    """

    def __init__(self, guide, desired, cap):
        self.guide = tuple(map(Fraction, guide))
        self.desired = tuple(map(Fraction, desired))
        if (not self.desired or len(self.desired) != len(self.guide)
                or min(self.desired) < 0 or sum(self.desired) != 1):
            raise ValueError("desired must be a probability law on the same type list")
        self.cap = cap
        self.mask_masses = observed_mask_masses(self.guide, cap)
        self.flow = _allocate(self.mask_masses, self.desired)
        self._guide_weights = integer_weights(self.guide)
        self._all_observable = sum(1 << i for i, p in enumerate(self.guide[:-1]) if p)
        self._report_weights = {}
        for mask, row in self.flow.items():
            weights = integer_weights(row)
            factor = gcd(*weights)
            self._report_weights[mask] = tuple(x // factor for x in weights)

    def law(self):
        """Recover the report mass from the implemented conditional kernels."""
        result = [Fraction(0)] * len(self.guide)
        for mask, mass in self.mask_masses.items():
            weights = self._report_weights[mask]
            total = sum(weights)
            for i, w in enumerate(weights):
                result[i] += mass * Fraction(w, total)
        return tuple(result)

    def draw(self, rng=None):
        """Sample the calibrated guide by its explicitly supplied probabilities."""
        rng = SystemRandom() if rng is None else rng
        return self.select(lambda: weighted_index(self._guide_weights, rng), rng)

    def select(self, draw_guide_type, rng=None):
        """Select from actual oracle calls. The caller may retain the sampled parents."""
        rng = SystemRandom() if rng is None else rng
        mask = 0
        last = len(self.guide)-1
        for _ in range(self.cap):
            if mask == self._all_observable:
                break
            seen = draw_guide_type()
            if seen != last:
                mask |= 1 << seen
        return weighted_index(self._report_weights[mask], rng)
