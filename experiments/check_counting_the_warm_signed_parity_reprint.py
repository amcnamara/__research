"""Compare the deterministic cavity recursion to literal, pinned microscopic masses."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random

from check_marked_temperature_response import literal_profiles
from check_recovering_signed_five_row_paths import scramble
from check_sat_loss_at_five_row_junctions import clause_weight
from correlated_bond_information import log_bounds
from counting_the_warm_signed_parity_reprint import WarmParityMarginals
from native_reprint_of_robust_matching_losses import raw_parity_rows
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from sampling_the_warm_signed_parity_reprint import WarmParityReprint
from signed_pair_summaries_on_affine_sat import clauses_for


ROWS = [((1, 2, 3), 1), ((2, 3, 4), 0), ((1, 3, 4), 0),
        ((1, 2, 4), 0), ((1, 2, 3), 0), ((2, 3, 4), 0)]


@cache
def private_histograms(dec):
    return literal_profiles(dec)[1]


def exact_sections(dec, t):
    source = [c for s, b in ROWS for c in clauses_for((s,), b)]
    model = WarmParityMarginals(source, dec, t)
    full, marked = {}, {}
    histograms = private_histograms(dec)
    local = {}
    for raw in range(8):
        hist = histograms[raw, 0]
        local[raw] = sum(k*v*t**k for k, v in hist.items())/sum(v*t**k for k, v in hist.items())
    for x in product((0, 1), repeat=4):
        full[x] = 2*prod(2*clause_weight(tuple(x[abs(v)-1] ^ (v < 0) for v in row), t, dec)
                         for row in source)
        marked[x] = sum(local[sum((x[abs(v)-1] ^ (v < 0)) << i for i, v in enumerate(row))]
                        for row in source)/(len(source)*(19+6*dec))
    odds_tests = sections = 0
    depths = Counter()
    epsilon = F(1, 8)
    for pattern in product((-1, 0, 1), repeat=4):
        pins = {i+1: b for i, b in enumerate(pattern) if b >= 0}
        fiber = {x: mass for x, mass in full.items() if all(x[v-1] == b for v, b in pins.items())}
        total = sum(fiber.values())
        approx = model.relative_partition(epsilon, pins)
        assert abs(approx/total-1) <= epsilon
        failure = sum(mass*sum((sum(x[i-1] for i in s) % 2) ^ b for s, b in ROWS)
                      for x, mass in fiber.items())/total/len(ROWS)
        assert abs(failure-model.parity_failure_fraction(epsilon, pins)) <= epsilon
        physical = sum(m*marked[x] for x, m in fiber.items())/total
        assert abs(physical-model.ordinary_failure_fraction(F(1, 2**25), pins)) <= F(1, 2**25)
        for i in range(1, 5):
            p = sum(m for x, m in fiber.items() if x[i-1])/total
            if i in pins:
                assert p == model.probability_one(i, pins, epsilon)
            else:
                cavity = model._model(pins)
                for depth in range(5):
                    estimate = model._one(i, cavity, depth)
                    if depth >= 4-len(pins):
                        assert estimate == p
                    else:
                        ratio = estimate*(1-p)/(p*(1-estimate))
                        if ratio != 1:
                            assert log_bounds(max(ratio, 1/ratio))[1] <= model.initial*model.gain**depth
                    depths[depth] += 1
                    odds_tests += 1
        sections += 1
    return sections, odds_tests, sorted(depths)


def received_pins(dec):
    source = [c for s, b in ROWS for c in clauses_for((s,), b)]
    rng = Random(922+dec)
    printed, rename = scramble(source, dec, rng)
    original = WarmParityMarginals(source, dec, F(7, 8))
    received = WarmParityMarginals.from_received(printed, F(7, 8))
    sampler = WarmParityReprint.from_received(printed, F(7, 8))
    for x in product((0, 1), repeat=4):
        pins = dict(enumerate(x, 1))
        observed = {abs(rename(v)): b ^ (rename(v) < 0) for v, b in pins.items()}
        assert original.relative_partition(F(1, 20), pins) == received.relative_partition(F(1, 20), observed)
        for fixed in (observed, dict(list(observed.items())[:2])):
            word = sampler.sample_exact(rng, pins=fixed)
            assert all(word[v] == b for v, b in fixed.items())
    return len(printed), 32


def numbered_marginals(dec):
    rows = list(raw_parity_rows(RobustMatchingLift([(-1, -2, -3)], 13)))
    source = [c for scope, rhs in rows for c in clauses_for((scope,), rhs)]
    law = WarmParityMarginals(source, dec, F(7, 8))
    assert 0 < law.gain < F(1, 1500)
    # Preserve actual late prefix fields. Only five source bits remain free.
    first = rows[len(rows)//2][0]
    free = list(first)+[v for v in law.names if v not in first][:2]
    pins = {v: (17*v).bit_count() % 2 for v in law.names if v not in free}
    weights = []
    for bits in product((0, 1), repeat=len(free)):
        word = {**pins, **dict(zip(free, bits))}
        failed = sum((sum(word[v] for v in s) % 2) ^ b for s, b in rows)
        weights.append((bits, failed))
    minimum = min(h for _, h in weights)
    masses = [(bits, h, law.q**(h-minimum)) for bits, h in weights]
    total = sum(m for _, _, m in masses)
    epsilon = F(1, 10000)
    for j, site in enumerate(free):
        p = sum(m for bits, _, m in masses if bits[j])/total
        approx = law.probability_one(site, pins, epsilon)
        assert abs(p-approx) <= epsilon/4
    expected = sum(h*m for _, h, m in masses)/total/len(rows)
    assert abs(law.parity_failure_fraction(epsilon, pins)-expected) <= epsilon
    # Divide by the exact complete physical zero section before comparing the huge partition.
    zero = next(h for bits, h in weights if not any(bits))
    counts = Counter(sum(pins.get(abs(v), 0) ^ (v < 0) for v in c) for c in source)
    zero_section = 2*prod(law.h[k]**v for k, v in counts.items())
    approx = law.relative_partition(epsilon, pins)/zero_section
    assert abs(approx*law.q**(zero-minimum)/total-1) <= epsilon
    return len(rows), len(pins), len(weights), law.depth(epsilon/(2*len(free))), float(expected)


if __name__ == "__main__":
    for dec, t in product((False, True), (F(1, 2), F(7, 8), F(1))):
        print("Pinned masses, deletion odds and depths", dec, t, exact_sections(dec, t), flush=True)
    assert 1972**2 < 31**2*4*1023
    for dec in (False, True):
        print("Pinned received-name full draws", dec, received_pins(dec), flush=True)
        print("Full numbered late prefix, exact free words and relative count", dec,
              numbered_marginals(dec), flush=True)
