"""Literal high-temperature coefficients, complete source masses, and two guarded examples."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod

from check_matching_sector_rarity_on_boolean_gates import hit_profile, intersections
from check_native_collision_penalties import integer_table, true_count, weight
from check_sat_loss_at_five_row_junctions import literal_masks, local_weight, loss, print_native
from flat_literal_corners_on_matching_gates import FlatMatchingCircuitLift, flat_guarded_cnf
from native_collision_penalties import NativeCollisionPenalties
from parity_scores_at_five_row_junctions import thermal_table
from temperature_prices_on_matching_collisions import TemperaturePrices


def log_coefficients(coeffs):
    """Positive-order rational coefficients of log H(1-e) from H'/H."""
    result = [F(0)]
    for m in range(1, len(coeffs)):
        lower = sum(i*result[i]*coeffs[m-i] for i in range(1, m))
        result.append((m*coeffs[m]-lower)/(m*coeffs[0]))
    return result


def literal_series(decorated):
    row = (1, 2, 3)
    anchor, last, blocks = print_native((row,), decorated)
    masks = literal_masks(blocks[0])
    logs = []
    total = 0
    for k in range(4):
        fixed = (1 << k) - 1
        hist = Counter(loss(masks, fixed | (rest << anchor))
                       for rest in range(1 << (last-anchor)))
        total += hist.total()
        coeffs = [F((-1)**i * sum(count*comb(j, i) for j, count in hist.items()), 2)
                  for i in range(6)]
        assert coeffs[0] == (4096 if decorated else 512)
        assert sum(count*F(3, 4)**j for j, count in hist.items()) == 2*thermal_table(decorated, F(3, 4))[k]
        logs.append(log_coefficients(coeffs))
    parity = [d-3*c+3*b-a for a, b, c, d in zip(*logs)]
    reference = [c+d-a-b for a, b, c, d in zip(*logs)]
    assert parity[:5] == [0, 0, 0, 0, F(1, 16)] and reference[1] == 3
    return total, parity[5]


def parity_contraction(decorated):
    for j in range(1, 32):
        t = F(j, 32)
        hs = thermal_table(decorated, t)
        sums, polarizations = [], []
        for truth in (0, 1):
            a, b = (local_weight(truth, i, t, decorated) for i in (0, 1))
            sums.append(a+b)
            polarizations.append((a-b)/(a+b))
        x0, x1 = polarizations
        if decorated:
            assert x0 == (1-t)*(2*t*t+3*t+3)/(3+8*t+3*t*t+2*t**3) and x1 == 0
        else:
            assert x0 == (1-t)*(t*t+2*t+3)/((1+t)*(t*t+3)) and x1 == (1-t)/(3+t)
        assert 0 <= x1 < x0 < 1 and sums[0] < sums[1]
        for k, actual in enumerate(hs):
            assert 2*actual == sums[0]**(3-k)*sums[1]**k*((1+t)-(1-t)*x0**(3-k)*x1**k)
        prices = TemperaturePrices(t, decorated)
        assert 0 < prices.r < 1 and 0 < prices.d < 1
    return 4*31


def partition_controls():
    base = ((1, 2, 3), (-1, 4, 5))
    total = 0
    for repeats, pins in ((1, 1), (2, 1), (1, 2)):
        source = NativeCollisionPenalties(base, repeats, pins)
        rows = tuple(source.rows())
        by_exterior = {}
        for word in range(1 << source.variables):
            counts = Counter(true_count(row, word) for row in rows)
            key = word % (1 << source.reference)
            by_exterior.setdefault(key, Counter())[tuple(counts[k] for k in range(4))] += 1
        for t, decorated in product((F(3, 4), F(7, 8), F(1)), (False, True)):
            hs = thermal_table(decorated, t)
            ints, scale = integer_table(hs)
            h0, h1, h2, h3 = hs
            if t == 1:
                absolute, b, u = 2*(h1**3*h3)**(2*repeats), F(1), F(1)
            else:
                absolute, b, u = TemperaturePrices(t, decorated).channel(repeats)
            pin = (h1*h2**2*h3)**pins
            d = h0*h1/(h2*h3)
            printed_scale = 1 << (len(rows)+1)
            scalar = (1 << (len(rows)+3))*absolute**3*b*pin
            observed_total = 0
            for key, hist in by_exterior.items():
                observed = sum(count*prod(x**power for x, power in zip(ints, counts))
                               for counts, count in hist.items())
                raw, ref = key % 32, key >> 5
                collided = all((true_count(row, raw) % 2 == 0) != ref for row in base)
                expected = scalar*weight(base, raw, hs)*d**(pins*ref)*u**int(collided)
                assert printed_scale*observed == expected*scale**len(rows)
                observed_total += observed
            if t == 1:
                microsites = source.variables+1+(10+3*decorated)*len(rows)
                assert printed_scale*observed_total == 1 << microsites
            total += 1
    return total


def guard_controls():
    fixtures = (((1,), (-2,)), ((1,), (-1,)))
    sizes = []
    for clauses, target in zip(fixtures, (2, 0)):
        lift, tag, valuation = flat_guarded_cnf(clauses, 2, 1)
        rows = tuple(lift.signed_rows())
        names = Counter(abs(v) for row in rows for v in row)
        gates, wires, n = len(lift.gates), len(lift.occurrences), 2*lift.fibers
        pairs = sum(comb(d, 2) for d in names.values())
        assert max(names.values()) == 32 and len(names) == n and len(rows) == 1792*gates
        sizes.append((gates, wires, n, pairs))
        tagged = 0
        seen = set()
        for word in range(16):
            vals = valuation(word)
            if not lift.values_ok(vals):
                continue
            raw = lift.raw_witness(vals)
            profile, errors = hit_profile(rows, raw)
            opposite, anti = hit_profile(rows, raw ^ ((1 << n)-1))
            assert profile == tuple(gates*a for a in (4, 1332, 12, 444))
            assert opposite == tuple(reversed(profile))
            assert set(anti).isdisjoint(errors) and len(anti)+len(errors) == len(rows)
            assert errors == lift.matching(vals) and not intersections(rows, errors)
            assert errors not in seen
            seen.add(errors)
            tagged += tag in errors
        assert tagged == target and len(seen) == 1+target
        fair_verified = F(tagged*(1 << (3*gates+wires+1)), 1 << (n+1))
        assert fair_verified == (F(1, 1 << 3098) if target else 0)
    assert sizes[0] == sizes[1] == (10, 9, 3138, 446592)
    return sizes[0]


def unique_yes_competitors():
    tested = 0
    for m in (1, 2, 3):
        clauses = [(1,), *((-1, -j) for j in range(2, m+2))]
        lift, tag, evaluate = flat_guarded_cnf(clauses, m+1, 1)
        gates = list(lift.gates)
        assert len(gates) == 4*m+7
        flag = 1 << (m+2)
        values = evaluate(flag)
        violations = [i for i, (x, y, z, c) in enumerate(gates)
                      if values[z] != ((values[x] & values[y]) ^ c)]
        gate, = violations
        x, y, z, c = gates[gate]
        assert x == y and z == c == 0
        gates[gate] = (x, y, z, 1)
        altered = FlatMatchingCircuitLift(gates)
        rows = tuple(lift.signed_rows())
        assert [tuple(map(abs, row)) for row in rows] == [tuple(map(abs, row)) for row in altered.signed_rows()]
        good, _ = hit_profile(rows, lift.raw_witness(evaluate(0)))
        originals, competitors = set(), set()
        for free in range(2*flag):
            values = evaluate(free)
            if lift.values_ok(values):
                originals.add(lift.matching(values))
            if not (free & flag) or free & 1:
                continue
            assert not lift.values_ok(values) and altered.values_ok(values)
            bad, errors = hit_profile(rows, altered.raw_witness(values))
            assert tuple(b-a for a, b in zip(good, bad)) == (2, -6, 6, -2)
            assert intersections(rows, errors) == 12 and tag in errors
            competitors.add(errors)
            tested += 1
        assert len(originals) == 3 and sum(tag in s for s in originals) == 2
        assert len(competitors) == 1 << (m+1) and not originals.intersection(competitors)
    return tested


def price_controls():
    for decorated in (False, True):
        hot = TemperaturePrices(1-F(1, 1 << 24), decorated)
        assert hot.single_site_bias_bound(110) < F(1, 1 << 19)
        assert hot.single_site_bias_bound(1 << 50) < F(1, 1 << 19)
        prices = TemperaturePrices(F(1, 2), decorated)
        h0, h1, h2, h3 = prices.hs
        # Complementing a legal one-gate literal histogram.
        assert prices.legal_orientation_odds(1, 2) == prices.d**2*(h0/h3)**440*(h2/h1)**1320
        factors = prices.one_list_normalizer(1, 4, 13, 2, 1)
        good, b, _ = prices.channel(2)
        assert factors == [(2, 1792+24*2*13+4+3+8), (good**3*b, 13),
                           (h1*h2*h2*h3, 1), (h0**4*h1**1332*h2**12*h3**444, 1),
                           (1+prices.d*prices.r**440, 1)]
        for gates, bits in product((1, 10, 100), (2, 16)):
            for pin in (False, True):
                repeats, pins = hot.budgets(gates, bits, pin)
                assert repeats > 2*gates and repeats*(1-hot.r) >= (319*gates+2+bits+3)/2
                assert pins*(1-hot.d) >= bits+1 if pin else pins == 1


if __name__ == "__main__":
    series = [literal_series(d) for d in (False, True)]
    identities = sum(parity_contraction(d) for d in (False, True))
    partitions = partition_controls()
    controls = guard_controls()
    competitors = unique_yes_competitors()
    price_controls()
    print(f"{sum(n for n, _ in series)} private assignments; parity fourth coefficient 1/16, "
          f"fifth coefficients {[str(c) for _, c in series]}, reference slope 3.")
    print(f"{identities} rational transfer identities and {partitions} complete native partitions "
          f"with 64 raw/reference marginals each.")
    print(f"Equal-size guards (gates, wires, sites, pairs) = {controls}; conditional tags 2/3 and 0. "
          "At t=1 the naked marks are fair; verified probabilities are 2^-3098 and 0.")
    print(f"{competitors} distinct twelve-collision competitors on three uniquely satisfiable inputs.")
