"""Budget relative count error by the square root of the number of adaptive decisions."""

from fractions import Fraction
from math import isqrt

from signed_prism_ports_as_general_perfect_matchings import GeneralCount


def root_budget(size,epsilon,rng,estimate=None):
    """Retain the original per-estimate failure probability and feasibility checks."""
    epsilon = Fraction(epsilon)
    if size < 0 or not 0 < epsilon < 1:
        raise ValueError("nonnegative total size and error strictly between zero and one required")
    count = GeneralCount(size,epsilon,rng,estimate)
    choices = 2 + size//2
    count.relative = epsilon / (4*(1 + isqrt(choices-1)))
    return count


def draw_exterior(model,rng,*,epsilon=Fraction(1,100),estimate=None):
    """Given the acquired general matching reference, return its named exterior word."""
    count = root_budget(sum(len(s.graph) for s in model.shores),epsilon,rng,estimate)
    return model.fiber.lift(model.choose_logical(rng,count),rng)
