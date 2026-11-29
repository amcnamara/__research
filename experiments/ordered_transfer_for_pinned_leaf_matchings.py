"""Exact native partition and microscopic draws along a supplied free-core order."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod
from random import SystemRandom

from native_heat_bath_with_unbounded_source_degree import bernoulli
from winding_at_signed_five_row_junctions import BITS


def _integer_weights(entries):
    """Remove one common rational factor from a positive local table."""
    denominator = lcm(*(x.denominator for x in entries))
    weights = tuple(x.numerator * (denominator // x.denominator) for x in entries)
    divisor = gcd(*weights)
    return tuple(x // divisor for x in weights)


@dataclass
class _Step:
    width: int
    keep: tuple
    field: tuple
    past_edges: tuple

    def advance(self, state, bit):
        weight = self.field[bit]
        for index, edge in self.past_edges:
            weight *= edge[2 * bit + state[index]]
        extended = state + (bit,)
        return weight, tuple(extended[j] for j in self.keep)


class OrderedLeafTransfer:
    """Exact transfer on an ObservedLeafLaw along a permutation of law.ports.

    Width counts processed sites with an unprocessed neighbor. Each suffix
    table has at most 2**width entries, even with parallel printed clauses.
    """

    def __init__(self, law, order):
        self.law = law
        self.order = tuple(order)
        if len(self.order) != len(law.ports) or set(self.order) != set(law.ports):
            raise ValueError("order must be a permutation of the free core sites")
        position = {v: i for i, v in enumerate(self.order)}
        last = {v: max((position[w] for w in law.neighbors[v]), default=-1)
                for v in self.order}
        self.steps = []
        frontier = ()
        zero_weight = 1
        for i, v in enumerate(self.order):
            index = {w: j for j, w in enumerate(frontier)}
            edges = tuple((index[w], _integer_weights(table[0] + table[1]))
                          for w, table in law.neighbors[v].items() if position[w] < i)
            field = _integer_weights(law.fields[v])
            extended = frontier + (v,)
            keep = tuple(j for j, w in enumerate(extended) if last[w] > i)
            self.steps.append(_Step(len(frontier), keep, field, edges))
            zero_weight *= field[0] * prod(edge[0] for _, edge in edges)
            frontier = tuple(extended[j] for j in keep)
        self.width = max((step.width for step in self.steps), default=0)

        # The zero word restores every omitted constant, including pinned pairs,
        # the shared anchor, closing pads and the local integer rescalings.
        self.scale = law.weight(dict.fromkeys(self.order, 0)) / zero_weight
        # tails[i] sums the factors charged at steps i and later, conditional
        # only on spins on the current frontier.
        self.tails = [None] * (len(self.order) + 1)
        self.tails[-1] = {(): 1}
        for i in reversed(range(len(self.order))):
            step = self.steps[i]
            totals = {}
            for state in product(BITS, repeat=step.width):
                completions = (step.advance(state, bit) for bit in BITS)
                totals[state] = sum(weight * self.tails[i+1][after]
                                    for weight, after in completions)
            self.tails[i] = totals

    def partition(self):
        return self.scale * self.tails[0][()]

    def prefix_mass(self, bits):
        """Absolute mass summed over every completion of this ordered prefix."""
        bits = tuple(bits)
        if len(bits) > len(self.order) or any(bit not in BITS for bit in bits):
            raise ValueError("expected a Boolean prefix of the supplied order")
        state, weight = (), 1
        for step, bit in zip(self.steps, bits):
            factor, state = step.advance(state, bit)
            weight *= factor
        return self.scale * (weight * self.tails[len(bits)][state])

    def sample(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        state, free = (), {}
        for i, (v, step) in enumerate(zip(self.order, self.steps)):
            weight, after_one = step.advance(state, 1)
            p = Fraction(weight * self.tails[i+1][after_one], self.tails[i][state])
            bit = free[v] = bernoulli(p, rng)
            state = after_one if bit else step.advance(state, 0)[1]
        return self.law.restore(free, rng)
