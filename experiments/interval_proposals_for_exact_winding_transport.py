"""Exact opposite-sector transport by probing one interval of an energy-lowering child."""

from fractions import Fraction
from random import SystemRandom

from near_double_width_winding_transport import (
    COLD, STRAIGHT, NearDoubleWidthEditor, best_interval, ceiling, excess, lower_parent,
)
from replica_exchange_on_four_row_winding_records import pinned
from straight_walls_on_the_cold_torus import column_defects


DIVISOR = 1140
HEIGHTS = tuple(z for z in range(16) if column_defects(z, 1).bit_count() == 1)
FAST = {a: tuple(b for b in HEIGHTS if (a ^ b).bit_count() == 3) for a in HEIGHTS}


def uniform_alternate(masks, joins, score):
    w = len(masks)
    full = [j for j, size in enumerate(joins) if size == 4]
    count = 2*min(len(full)//2, max(0, score-2*w)//8)
    toggled = set(full[:count])
    uniform = []
    state = 0
    for j in range(w):
        uniform.append(state)
        if j in toggled:
            state ^= 15
    cost = [m.bit_count()-1+k-4*(j in toggled) for j, (m, k) in enumerate(zip(masks, joins))]
    return tuple(uniform), cost


def parent_and_interval(cols, sector):
    """Return the unique representation to use in the incoming mass calculation."""
    cols = pinned(cols)
    w = len(cols)
    score = excess(cols, sector)
    if 2*score <= w:
        raise ValueError("only a high record sends residual mass to its parent")
    if sector == 0:
        return lower_parent(cols, sector, DIVISOR), None
    masks = [column_defects(x, 1) for x in cols]
    joins = [(x^y).bit_count() for x, y in zip(cols, (*cols[1:], cols[0]))]
    straight = max(STRAIGHT, key=lambda g: sum(bool(mask & column_defects(g, 1)) for mask in masks))
    row = column_defects(straight, 1)
    uniform, cost = uniform_alternate(masks, joins, score)
    budget = w+ceiling(w, DIVISOR)+20
    if sum(cost) <= budget:
        return tuple(uniform), None
    gain = [c+2*int(not m & row) for c, m in zip(cost, masks)]
    inside = best_interval(cost, gain, budget+12)
    raw = tuple(uniform[j] if j in inside else v ^ straight for j, v in enumerate(cols))
    parent = pinned(raw)
    if 5*(score-excess(parent, 0)) >= w:
        return parent, None
    start = next((j for j in inside if (j-1) % w not in inside), 0)
    return parent, (straight, start, len(inside), 15 if raw[0] & 1 else 0)


def interval_probe(parent, label, rng):
    """Draw the interval interior and return its exact unconditional interior probability."""
    height, start, length, offset = label
    w = len(parent)
    child = [v ^ height ^ offset for v in parent]
    prev = None
    fair = active = fast = 0
    for step in range(length):
        if prev not in FAST:
            value = rng.randrange(16)
            fair += 1
        else:
            coin = rng.randrange(8192)
            value = coin if coin < 16 else FAST[prev][(coin-16)//4088]
            active += 1
            fast += int(value in FAST[prev])
        child[(start+step) % w] = value
        prev = value
    probability = Fraction(4089**fast, 16**fair*8192**active)
    return tuple(child), probability


class IntervalWindingEditor(NearDoubleWidthEditor):
    def parent(self, cols, sector):
        return parent_and_interval(cols, sector)[0]

    def try_child(self, cols, sector, rng):
        w = self.width
        label = None
        if rng.randrange(2) == 0:
            word = rng.getrandbits(4*w-1) << 1
            child = tuple((word >> (4*j)) & 15 for j in range(w))
            probe_probability = Fraction(1, 2*self.atoms)
        else:
            if sector != 0:
                return None
            label = (rng.choice(STRAIGHT), rng.randrange(w), rng.randrange(w+1), 15*rng.randrange(2))
            child, interior = interval_probe(cols, label, rng)
            if child[0] & 1:
                return None
            probe_probability = interior/(16*w*(w+1))
        other = 1-sector
        score = excess(child, other)
        if 2*score <= w or parent_and_interval(child, other) != (cols, label):
            return None
        drop = score-excess(cols, sector)
        assert 760*drop >= w
        chance = COLD**drop*self.partition[sector]/(self.partition[other]*probe_probability)
        assert 0 < chance <= Fraction(1, 4)
        return child if rng.randrange(chance.denominator) < chance.numerator else None

    def incoming(self, cols, sector, rng=None):
        """An odd number of successive successful probes selects the first child."""
        rng = SystemRandom() if rng is None else rng
        first = None
        odd = False
        while True:
            child = self.try_child(cols, sector, rng)
            if child is None:
                return first if odd else None
            if first is None:
                first = child
            odd = not odd
            cols, sector = child, 1-sector
