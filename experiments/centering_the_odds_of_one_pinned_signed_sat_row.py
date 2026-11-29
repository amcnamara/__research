"""Estimate a conditional by retuning the one addressed row through a probability of one half."""

from fractions import Fraction as F

from rounding_noisy_conditionals_on_cold_sat_row_bases import profile_from_row_coins, read_tilted


CALIBRATION_ERROR = F(9, 250)


def centered_coin(observe):
    """Each reply concerns the same bit with its failure odds multiplied by the rational factor."""
    def above(tilt):
        return observe(tilt) >= F(1, 2)

    def power(k):
        return F(1 << k) if k >= 0 else F(1, 1 << -k)

    low_power, high_power = -24, 24
    if above(power(low_power)):
        return F(1)
    if not above(power(high_power)):
        return F(0)
    while high_power-low_power > 1:
        middle = (low_power+high_power)//2
        if above(power(middle)):
            high_power = middle
        else:
            low_power = middle
    low, high = power(low_power), power(high_power)
    while (high-low)*2048 > low:
        middle = (low+high)/2
        if above(middle):
            high = middle
        else:
            low = middle
    return 1/(1+low)


def calibrated_profile(rows, signs, names, gauge, reader, rng):
    def choose_coin(translated, pins, address, observe):
        exponent = 26*len(pins)+52
        return centered_coin(lambda tilt: read_tilted(translated, pins, exponent, address, tilt, observe))

    return profile_from_row_coins(rows, signs, names, gauge, reader, rng, choose_coin)
