"""Literal exposure budgets, exact affine atom tails, and registered replication."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import exp
from random import Random

from native_affine_component_exposures import component_masks, exposure, minimized_loss, star_banks
from repeated_star_parities_in_the_signed_socket_lift import DEGREE, sizing


def literal_charges():
    rng = Random(93772)
    comparisons = tails = component_words = 0
    for width in (5, 6, 7):
        for repeat in range(8):
            rows = []
            for i in range(3):
                for sign in (1, -1):
                    for _ in range(3):
                        a, b = rng.sample(range(1, width+1), 2)
                        rows.append((sign*(width+i+1), rng.choice((-a,a)), rng.choice((-b,b))))
            banks = star_banks(rows[6:] if repeat % 2 else rows)
            loss = [minimized_loss(banks, x) for x in range(1 << width)]
            for mask in range(1, 1 << width):
                charge = exposure(banks, mask)
                buckets = {}
                for x, value in enumerate(loss):
                    fixed = x & ~mask
                    low, high = buckets.get(fixed, (value, value))
                    buckets[fixed] = min(value, low), max(value, high)
                assert all(hi-lo <= charge for lo, hi in buckets.values())
                comparisons += len(buckets)
            # Vary signs, rank, partial component deletions, and untouched names.
            candidate = [sum(1 << p for p in places) for places in combinations(range(width), 4)]
            kept = rng.sample(candidate, repeat % 3)
            base = rng.randrange(1 << width)
            groups = component_masks(width, kept)
            fiber = [x for x in range(1 << width)
                     if all(((x ^ base) & mask).bit_count()%2 == 0 for mask in kept)]
            product_size = 1
            for mask in groups:
                product_size *= len({x & mask for x in fiber})
                edges = sum(bool(mask & row) for row in kept)
                assert mask.bit_count() <= 3*edges+1
            assert product_size == len(fiber)
            component_words += len(fiber)
            square_cost = sum(exposure(banks, mask)**2 for mask in groups)
            histogram = Counter(loss[x] for x in fiber)
            mean = Fraction(sum(x*y for x,y in histogram.items()), len(fiber))
            for threshold in range(max(histogram)+1):
                if threshold < mean:
                    p = Fraction(sum(m for v,m in histogram.items() if v <= threshold), len(fiber))
                    assert square_cost and p <= exp(-float(2*(mean-threshold)**2/square_cost))+1e-13
                    tails += 1
    return comparisons, component_words, tails


def registered_sizes():
    checked = 0
    for bits in (1, 8000, 35000):
        m = 1 << bits
        for power in (4, 6):
            copies, _, _ = sizing(m, 60*m, separated=True, replication_power=power)
            first = max(2**16*DEGREE, (m+1)**power, (100*DEGREE)**4096)
            assert copies == DEGREE*((first+DEGREE-1)//DEGREE)
            if bits == 35000:
                assert (m+1)**power <= copies < (m+1)**power + DEGREE
            checked += 1
    return checked


if __name__ == "__main__":
    print("Exact changed-block ranges, affine words and finite tail comparisons", literal_charges())
    print("Registered separated sizing cases at powers four and six", registered_sizes())
