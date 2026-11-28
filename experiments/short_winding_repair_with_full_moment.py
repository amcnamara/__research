"""A one-source proposal with a 1.27-width hard cap and almost unit reverse moment."""

from collections import defaultdict
from fractions import Fraction
from random import SystemRandom

from clipped_winding_repairs_on_the_cold_torus import axis_distance, ball_probability, strip_atom
from directed_walls_on_the_cold_torus import PeriodicStrip, lift_columns
from near_double_width_winding_transport import COLD, STRAIGHT, best_interval
from replica_exchange_on_four_row_winding_records import pinned
from straight_walls_on_the_cold_torus import column_defects


def interval_parent(target, straight, interval):
    return pinned(tuple(0 if i in interval else x ^ straight for i, x in enumerate(target)))


def cyclic_interval(width, start, length):
    return {(start+j) % width for j in range(length)}


def parent_for_moment(target):
    """Buy a circular interval of the target while keeping the other columns."""
    target = pinned(target)
    w = len(target)
    limit = 27*w//100
    if limit < 24:
        return target
    masks = [column_defects(x, 1) for x in target]
    straight = max(STRAIGHT, key=lambda c: sum(bool(mask & column_defects(c, 1)) for mask in masks))
    row = column_defects(straight, 1)
    cost = [mask.bit_count()-1+(a^b).bit_count()
            for mask, a, b in zip(masks, target, (*target[1:], target[0]))]
    if sum(cost) <= limit:
        return (0,)*w
    gain = [c+2*int(not (mask & row)) for c, mask in zip(cost, masks)]
    chosen = best_interval(cost, gain, limit-8)
    return interval_parent(target, straight, chosen)


def interval_preimages(source, straight, interval, radius):
    """Count pinned target candidates mapping to this source within the edit budget."""
    w = len(source)
    total = 0
    for offset in (0, 15):
        if any(source[j] != offset for j in interval):
            continue
        # The difference is free on the cleared interval and constant outside.
        allowed = [range(16) if j in interval else (straight ^ offset,) for j in range(w)]
        for root in allowed[0]:
            if root & 1:
                continue
            masses = {(root, 0): 1}
            for j in range(w):
                following = defaultdict(int)
                for (x, cost), count in masses.items():
                    base = cost + column_defects(x, 1).bit_count()-1
                    for y in (allowed[j+1] if j+1 < w else (root,)):
                        new_cost = base+(x ^ y).bit_count()
                        if new_cost <= radius-w:
                            following[y, new_cost] += count
                masses = following
            total += sum(masses.values())
    return total


class ShortWindingProposal:
    def __init__(self, width):
        self.width = width
        self.source = PeriodicStrip(width, COLD, "trivial")
        self.target = PeriodicStrip(width, COLD, "target")
        self.radius = 127*width//100

    def edit(self, source, rng=None):
        rng = SystemRandom() if rng is None else rng
        w = self.width
        if len(source) != w or any(c not in range(16) for c in source):
            raise ValueError("expected one full trivial-sector record")
        source = pinned(source)
        if rng.getrandbits(w) == 0:
            bits = rng.getrandbits(4*w-1) << 1
            target = tuple((bits >> (4*j)) & 15 for j in range(w))
            interval = cyclic_interval(w, rng.randrange(w), rng.randrange(w+1))
            parent = interval_parent(target, rng.choice(STRAIGHT), interval)
            if parent == source and axis_distance(source, target) <= self.radius:
                return target
        else:
            target = self.target.draw(rng)
            if axis_distance(source, target) <= self.radius:
                return target
        return source

    def score(self, columns):
        """Exact marginal proposal probability of a specified axis-defect record."""
        w = self.width
        if len(columns) != w or any(c not in range(16) for c in columns):
            raise ValueError("expected one full target record")
        x = pinned(columns)
        p0 = strip_atom(self.source, x)
        independent = (strip_atom(self.target, x)*ball_probability(self.source, x, self.radius)
                       + p0*(1-ball_probability(self.target, x, self.radius)))
        incoming = Fraction(0)
        matched = 0
        for start in range(w):
            for length in range(w+1):
                interval = cyclic_interval(w, start, length)
                for height in STRAIGHT:
                    parent = interval_parent(x, height, interval)
                    if axis_distance(parent, x) <= self.radius:
                        incoming += strip_atom(self.source, parent)
                    matched += interval_preimages(x, height, interval, self.radius)
        space = (1 << (4*w-1))*4*w*(w+1)
        supplement = (incoming+p0*(space-matched))/space
        return independent+(supplement-independent)/(1 << w)

    def draw_native(self, model, rng=None):
        rng = SystemRandom() if rng is None else rng
        source = self.source.draw(rng)
        target = self.edit(source, rng)
        return source, target, lift_columns(model, target, rng)
