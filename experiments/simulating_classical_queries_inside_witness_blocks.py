"""Online exact conditional samples using the shared-prefix simulator of BBGM."""

from fractions import Fraction
from functools import lru_cache
from math import lcm


def pick(weights, rng):
    """Draw with rational relative weights, including zero entries."""
    denominator = lcm(*(weight.denominator for weight in weights))
    integers = [int(weight * denominator) for weight in weights]
    ticket = rng.randrange(sum(integers))
    for choice, mass in enumerate(integers):
        if ticket < mass:
            return choice
        ticket -= mass
    raise AssertionError("Unreachable draw")


class BlockLaws:
    def __init__(self, zero_weights, one_weights):
        count = len(zero_weights)
        if count < 2 or count & (count - 1) or len(one_weights) != count:
            raise ValueError("Both laws must describe the same nonempty bit cube")
        self.width = count.bit_length() - 1
        self.laws = []
        for weights in (zero_weights, one_weights):
            total = sum(weights)
            if total <= 0 or min(weights) < 0:
                raise ValueError("A probability law needs nonnegative mass and positive total")
            self.laws.append(tuple(Fraction(w, total) for w in weights))

    @lru_cache(None)
    def masses(self, mask, values):
        return tuple(sum(p for word, p in enumerate(law) if word & mask == values)
                     for law in self.laws)

    @lru_cache(None)
    def split(self, mask, values, site):
        if site not in range(self.width) or mask & (1 << site):
            raise ValueError("An unseen local address is needed")
        bit = 1 << site
        children = [self.masses(mask | bit, values | (outcome * bit)) for outcome in (0, 1)]
        common = tuple(min(pair) for pair in children)
        parent = self.masses(mask, values)
        # Before obtaining the edge, either return an outcome or reveal the edge.
        unknown = (*common, min(parent) - sum(common))
        # All old and new revelations draw from the same residual measure.
        residual = tuple(tuple(pair[label] - q for pair, q in zip(children, common))
                         for label in (0, 1))
        return unknown, residual


class OnlineBlock:
    """A caller sees only read values. The outer query callback is charged once."""

    def __init__(self, laws, query_label, rng):
        self.laws = laws
        self.query_label = query_label
        self.rng = rng
        self.label = None
        self.mask = 0
        self.values = 0

    def read(self, site):
        if site not in range(self.laws.width):
            raise ValueError("Local query outside the block")
        bit = 1 << site
        if self.mask & bit:
            return int(bool(self.values & bit))
        unknown, residual = self.laws.split(self.mask, self.values, site)
        if self.label is None:
            choice = pick(unknown, self.rng)
            if choice == 2:
                self.label = self.query_label()
        if self.label is not None:
            choice = pick(residual[self.label], self.rng)
        self.mask |= bit
        self.values |= choice * bit
        return choice
