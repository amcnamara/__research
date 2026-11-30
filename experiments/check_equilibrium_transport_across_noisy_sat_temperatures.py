"""Check signed SAT endpoint constants, equilibrium exchanges, and projected Gibbs paths."""

from fractions import Fraction as F
from itertools import product
from math import prod, sqrt

from included_rows_at_one_common_sat_temperature import grid_weight


def endpoint_prices():
    w = grid_weight(2777)
    t = (1 - w) / (1 + w) + F(1, 10**6)
    probe = (1 - t) / (1 + t)
    assert grid_weight(2778) < probe < w
    # Lower bound log((1+w)/(1+probe)); upper bound log(w/probe).
    lower = (w - probe) / (1 + w) - F(15, 1000) * (w - probe) / probe
    assert lower > F(174, 10**9)
    assert F(1, 1025) + F(1, 10000) + F(1, 10**6) < F(11, 10000)
    return w, probe, lower


def law(losses, w):
    weights = [w ** loss for loss in losses]
    total = sum(weights)
    return [x / total for x in weights]


def swap_probability(hot, cold):
    return sum(min(a * d, b * c) for a, c in zip(hot, cold)
               for b, d in zip(hot, cold))


def check_swaps():
    for m in range(1, 33):
        odds = 2**m
        hot = [F(1, 1 + odds), F(odds, 1 + odds)]
        cold = hot[::-1]
        assert swap_probability(hot, cold) == F(2, 1 + odds)


def check_signed_fibers():
    masks = (1, 2, 3, 3)  # Retain the opposed-duplicate and frustrated triangle controls.
    schedules = 0
    for signs in product((0, 1), repeat=len(masks)):
        losses = [sum(((name & row).bit_count() % 2) ^ sign
                      for row, sign in zip(masks, signs)) for name in range(4)]
        w = F(3, 4)
        for steps in (1, 2, 5, 9):
            weights = [w ** (2 * i) for i in range(steps + 1)]
            partition = lambda v: sum(v ** loss for loss in losses)
            overlaps = []
            for i in range(steps):
                left, right = weights[i:i + 2]
                mid = w ** (2 * i + 1)
                hot, cold = law(losses, left), law(losses, right)
                overlap = partition(mid)**2 / (partition(left) * partition(right))
                direct = sum(sqrt(float(a * b)) for a, b in zip(hot, cold))**2
                assert abs(direct - float(overlap)) < 2e-14
                assert all(sum(a for a, e in zip(hot, losses) if e <= j)
                           <= sum(a for a, e in zip(cold, losses) if e <= j)
                           for j in range(len(masks) + 1))
                overlaps.append(overlap)
            assert prod(overlaps) >= w ** (max(losses) - min(losses))
            schedules += 1
    return schedules


if __name__ == "__main__":
    w, probe, lower = endpoint_prices()
    check_swaps()
    print("Hot dyadic weight, higher-activity probe, certified rate:", w, probe, float(lower))
    print("Exact two-energy equilibrium controls:", 32)
    print("Signed finite schedules with literal projector checks:", check_signed_fibers())
