"""Actual clipped target coupling and exact atom scoring for a fixed edit budget."""

from collections import defaultdict
from fractions import Fraction
from math import prod
from random import SystemRandom

from directed_walls_on_the_cold_torus import GROUND, PeriodicStrip, lift_columns
from straight_walls_on_the_cold_torus import column_defects


STRAIGHT = tuple(h for h in GROUND if not (h & 1))


def axis_distance(source, target):
    difference = tuple(x ^ y for x, y in zip(source, target, strict=True))
    return sum(column_defects(x, 1).bit_count()+(x ^ y).bit_count()
               for x, y in zip(difference, (*difference[1:], difference[0])))


def strip_atom(strip, cols):
    return Fraction(prod(strip.matrix[x][y] for x, y in zip(cols, (*cols[1:], cols[0]))),
                    strip.total)


def ball_probability(strip, fixed, radius):
    """Mass of the edit ball in the opposite sector, with the other word fixed."""
    if radius >= 8*strip.width:
        return Fraction(1)
    total = 0
    for root in strip.starts:
        masses = {(root, 0): 1}
        for j, (a, b) in enumerate(zip(fixed, (*fixed[1:], fixed[0]))):
            following = defaultdict(int)
            last = j+1 == strip.width
            for (x, cost), mass in masses.items():
                delta = a ^ x
                base = cost + column_defects(delta, 1).bit_count()
                if base > radius:
                    continue
                for y in ((root,) if last else range(16)):
                    new_cost = base+(delta ^ b ^ y).bit_count()
                    if new_cost <= radius:
                        following[y, new_cost] += mass*strip.matrix[x][y]
            masses = following
        total += sum(masses.values())
    return Fraction(total, strip.total)


class ClippedWindingProposal:
    """Use the independent target inside the budget and a uniform straight wall outside."""

    def __init__(self, width, activity, radius):
        self.source = PeriodicStrip(width, activity, "trivial")
        self.target = PeriodicStrip(width, activity, "target")
        if type(radius) is not int or radius < width:
            raise ValueError("a winding repair needs at least one edit per column")
        self.radius = radius

    def draw_pair(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        source = self.source.draw(rng)
        target = self.target.draw(rng)
        if axis_distance(source, target) <= self.radius:
            return source, target, True
        height = rng.choice(STRAIGHT)
        return source, tuple(x ^ height for x in source), False

    def draw_word(self, model, rng=None):
        rng = SystemRandom() if rng is None else rng
        _, cols, _ = self.draw_pair(rng)
        return lift_columns(model, cols, rng)

    def score(self, columns):
        x = tuple(columns)
        if len(x) != self.target.width or any(c not in range(16) for c in x):
            raise ValueError("expected a complete four-bit column record")
        value = strip_atom(self.target, x)*ball_probability(self.source, x, self.radius)
        for height in STRAIGHT:
            y = tuple(c ^ height for c in x)
            rejected = 1-ball_probability(self.target, y, self.radius)
            value += strip_atom(self.source, y)*rejected/4
        return value
