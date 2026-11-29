"""Fix pivot values using worst-case changes of the *summed* exterior costs."""

from fractions import Fraction
from itertools import product

from minimizing_planar_fano_bands import Factor
from small_components_of_the_balanced_exterior import ExteriorComponents
from switching_the_total_loss_of_pivot_tables import (
    chain_minimum, local_tables, mixed_ranges, positive_curvatures, switching_bits,
)


def pin_price(tables, pivot, pins, context_budget):
    """Return the two worst increases over choosing the better pivot in each context."""
    factors = [f for f in tables.values() if pivot in f.sites]
    neighbors = sorted({v for f in factors for v in f.sites} - pins.keys() - {pivot})
    if len(neighbors) > context_budget:
        raise ValueError("first difference exceeds the common-context budget")
    prices = [0, 0]
    for bits in product((0, 1), repeat=len(neighbors)):
        word = pins | dict(zip(neighbors, bits))
        word[pivot] = 0
        cost0 = sum(f.value(word) for f in factors)
        word[pivot] = 1
        delta = sum(f.value(word) for f in factors) - cost0
        prices[0] = max(prices[0], -delta)
        prices[1] = max(prices[1], delta)
    return tuple(prices)


def fix_pivots(tables, pivots, context_budget, budget):
    if budget < 0:
        raise ValueError("a nonnegative pin budget is required")
    pins, charge = {}, 0
    while pivots - pins.keys():
        choices = ((cost, pivot, bit) for pivot in sorted(pivots - pins.keys())
                   for bit, cost in enumerate(pin_price(tables, pivot, pins, context_budget)))
        cost, pivot, bit = min(choices)
        if charge + cost > budget:
            break
        pins[pivot] = bit
        charge += cost
    return pins, charge


def restricted_tables(tables, pins):
    residual = {}
    for key, factor in tables.items():
        sites = tuple(v for v in factor.sites if v not in pins)
        costs = {b: factor.value(pins | dict(zip(sites, b)))
                 for b in product((0, 1), repeat=len(sites))}
        residual[key] = Factor(sites, costs)
    return residual


def received_word(rows, bit_budget, context_budget, pin_budget=0):
    """Return literal loss, a named word, the additive guarantee and its fixed pivots."""
    model = ExteriorComponents(rows)
    tables = local_tables(model, bit_budget)
    pins, charge = fix_pivots(tables, model.pivots, context_budget, pin_budget)
    reduced = restricted_tables(tables, pins)
    ranges = mixed_ranges(reduced, context_budget)
    switch = switching_bits(model.pivots - pins.keys(), ranges)
    correction = positive_curvatures(ranges, switch)
    remaining, _, _ = chain_minimum(reduced, switch, correction, 15)
    loss, word = model.complete_pivots(pins | remaining, bit_budget)
    return loss, word, charge + Fraction(sum(correction.values()), 2), pins
