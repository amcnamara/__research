"""Exact cold transport using a decreasing-energy map between the two sectors."""

from fractions import Fraction as F
from random import SystemRandom

from directed_walls_on_the_cold_torus import PeriodicStrip, lift_columns
from replica_exchange_on_four_row_winding_records import exchange, pinned
from straight_walls_on_the_cold_torus import column_defects


COLD = F(1, 2**256)
STRAIGHT = tuple(c for c in range(0, 16, 2) if column_defects(c, 1).bit_count() == 1)


def ceiling(n, d):
    return -(-n//d)


def excess(cols, sector):
    return sum(column_defects(x, sector).bit_count()+(x^y).bit_count()
               for x, y in zip(cols, (*cols[1:], cols[0]))) - sector*len(cols)


def best_interval(cost, gain, budget):
    """A circular interval maximizing the saved energy under a nonnegative budget."""
    w = len(cost)
    end = total = saved = 0
    best, first, length = -1, 0, 0
    for start in range(w):
        while end < start+w and total+cost[end % w] <= budget:
            total += cost[end % w]
            saved += gain[end % w]
            end += 1
        if saved > best:
            best, first, length = saved, start, end-start
        if end > start:
            total -= cost[start]
            saved -= gain[start]
        else:
            end += 1
    return {(first+j) % w for j in range(length)}


def lower_parent(cols, sector, divisor=90, shave=0):
    """Map a high record to a lower-excess opposite-sector record."""
    cols = pinned(cols)
    w = len(cols)
    if 2*excess(cols, sector) <= w:
        raise ValueError("only high records have a lower parent")
    horizontal = [(x^y).bit_count() for x, y in zip(cols, (*cols[1:], cols[0]))]
    budget = w+(ceiling(w, divisor) if divisor is not None else 0)+20-shave
    if sector == 0:
        cost = [column_defects(x, 1).bit_count()-1+k for x, k in zip(cols, horizontal)]
        if sum(cost) <= budget:
            return (0,)*w
        stop, used = 0, 0
        while used < budget:
            used += cost[stop]
            stop += 1
        return pinned((0,)*stop+cols[stop:])

    masks = [column_defects(x, 1) for x in cols]
    straight = max(STRAIGHT, key=lambda c: sum((mask & column_defects(c, 1)) != 0 for mask in masks))
    row_mask = column_defects(straight, 1)
    # A uniform source-column sign change clears four target defects at this join.
    changes = 2*(max(0, sum(horizontal)-3*w)//8)
    selected = set([i for i, k in enumerate(horizontal) if k == 4][:changes])
    assert len(selected) == changes
    uniform = []
    state = 0
    for i in range(w):
        uniform.append(state)
        if i in selected:
            state ^= 15
    cost = [mask.bit_count()-1+k-4*(i in selected)
            for i, (mask, k) in enumerate(zip(masks, horizontal))]
    if sum(cost) <= budget:
        return tuple(uniform)
    gain = [c+2*int(not (mask & row_mask)) for c, mask in zip(cost, masks)]
    interval = best_interval(cost, gain, budget+12)
    return pinned(tuple(uniform[i] if i in interval else x^straight for i, x in enumerate(cols)))


class NearDoubleWidthEditor:
    """Condition an exact two-sector transport on the specified source draw."""

    def __init__(self, width):
        self.width = width
        self.strips = (PeriodicStrip(width, COLD, "trivial"), PeriodicStrip(width, COLD, "target"))
        self.partition = (self.strips[0].partition, self.strips[1].partition/COLD**width)
        self.atoms = 1 << (4*width-1)

    def incoming(self, cols, sector, rng):
        """Choose a higher child with its residual mass divided by this atom mass."""
        w = self.width
        other = 1-sector
        word = rng.getrandbits(4*w-1) << 1
        child = tuple((word >> (4*j)) & 15 for j in range(w))
        child_score = excess(child, other)
        if 2*child_score <= w or lower_parent(child, other) != cols:
            return None
        drop = child_score-excess(cols, sector)
        assert 60*drop >= w
        chance = self.atoms * COLD**drop * self.partition[sector]/self.partition[other]
        assert 0 <= chance <= 1
        if rng.randrange(chance.denominator) >= chance.numerator:
            return None
        if self.incoming(child, other, rng) is None:
            return child
        return None

    def parent(self, cols, sector):
        return lower_parent(cols, sector)

    def is_low(self, cols, sector):
        return 2*excess(cols, sector) <= self.width

    def edit(self, source, rng=None):
        rng = SystemRandom() if rng is None else rng
        if len(source) != self.width or any(c not in range(16) for c in source):
            raise ValueError("expected one trivial-sector column word")
        source = pinned(source)
        if self.width < 16:
            return exchange(source, self.strips[1].draw(rng))[1]
        child = self.incoming(source, 0, rng)
        if child is not None:
            return child
        if not self.is_low(source, 0):
            return self.parent(source, 0)
        while True:
            target = self.strips[1].draw(rng)
            if self.is_low(target, 1) and self.incoming(target, 1, rng) is None:
                return target

    def draw_native(self, model, rng=None):
        rng = SystemRandom() if rng is None else rng
        source = self.strips[0].draw(rng)
        target = self.edit(source, rng)
        return source, target, lift_columns(model, target, rng)
