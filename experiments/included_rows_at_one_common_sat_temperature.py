"""One retained SAT equation at a common rational temperature, including its own weight."""

from functools import cache
from fractions import Fraction

from shortened_currents_and_sampled_star_equations import near_square_sample
from synthesizing_pauli_clause_updates import parity


GRID_SIZE = 4096
GRID_BITS = 28


@cache
def grid_weight(index):
    """Give an exactly certified dyadic weight in the requested log-temperature cell."""
    if not 0 <= index < GRID_SIZE:
        raise ValueError("invalid temperature index")
    denominator = 1 << GRID_BITS
    numerator = round(denominator * 2 ** (-8 * (index + 0.5) / GRID_SIZE))
    powered = numerator ** GRID_SIZE
    upper = 1 << (GRID_BITS * GRID_SIZE - 8 * index)
    lower = upper >> 8
    if not lower <= powered <= upper:
        raise ArithmeticError("the proposed dyadic is outside its exact interval")
    return Fraction(numerator, denominator)


def included_row_trial(rows, target, variables, rng, predict_loss, flip=Fraction(0)):
    """The callback gets all retained observed records, the included address and one weight."""
    flip = Fraction(flip)
    if not 0 <= flip < Fraction(1, 2):
        raise ValueError("the label flip probability must be in [0, 1/2)")
    _, retained = near_square_sample(rows, variables, rng)
    if not retained:
        return 0
    gauge = rng.getrandbits(variables)
    records = []
    for i in retained:
        noise = rng.randrange(flip.denominator) < flip.numerator
        sign = ((target >> i) & 1) ^ parity(rows[i] & gauge) ^ noise
        records.append((rows[i], sign))
    answer = predict_loss(tuple(records), rng.randrange(len(retained)), grid_weight(rng.randrange(GRID_SIZE)))
    if not 0 <= answer <= 1:
        raise ValueError("the included-row prediction must lie in [0, 1]")
    return answer
