"""Exact finite controls for the fixed-girth guard and the original hard-gap attachment."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from frozen_cells_for_ordered_binary_projections import cyclic_cells, cyclic_templates
from high_girth_guards_for_literal_priorities import enumerate_layers, guard_certificate, signed_lift
from winding_at_signed_five_row_junctions import floor_log2, thermal_table


def translated_layers():
    n, types = cyclic_templates("linear")
    layers = []
    for offsets, owner in types:
        head = 0 if owner < 0 else owner
        shifts = [(v - offsets[head]) % n for i, v in enumerate(offsets) if i != head]
        layers.append(tuple(tuple((i + d) % n for i in range(n)) for d in shifts))
    rows = signed_lift(layers, 3)
    assert {frozenset(row) for row in rows} == {frozenset(row) for row in cyclic_cells(1)}
    owned = {v: [] for v in range(1, n + 1)}
    for neg, a, b in rows[:3 * n]:
        owned[-neg].append({a, b})
    maxima = []
    for w in range(1, 5):
        maximum = 0
        for vertices in combinations(owned, w):
            subset = set(vertices)
            supported = sum(not pair.isdisjoint(subset) for v in vertices for pair in owned[v])
            maximum = max(maximum, supported)
        maxima.append(maximum)
    assert guard_certificate(rows, n, 3, 5, 4, 2)
    assert not guard_certificate(rows, n, 3, 6, 4, 2)
    assert not guard_certificate(rows, n, 3, 5, 4, 1)
    toy = tuple(enumerate_layers(2, 2))
    assert len(toy) == len(set(toy)) == 16
    return maxima, sum(comb(n, w) for w in range(1, 5)), len(toy)


def negative_layer_bounds():
    checked = 0
    for n in range(2, 65):
        for w in range(1, n + 1):
            # The intersection with the first permutation's preimage is hypergeometric.
            miss = sum(F(comb(w, j) * comb(n - w, w - j), comb(n, w)) *
                       F(comb(n - w, j), comb(n, j))
                       for j in range(max(0, 2 * w - n), min(w, n - w) + 1))
            assert miss <= (1 - F(w, n) ** 2) ** w
            checked += 1
    return checked


def clause_budgets():
    tests = 0
    for n in (600, 601, 623, 624, 1009):
        local = 56 * n
        period = 9 * (local + 1)
        for residue in range(period):
            original = 2 * period + residue
            copies = original // period
            printed = original + copies * (local + 1)
            assert 7350 * 4 * (n // 24) * copies >= printed
            assert 10 * original >= 9 * printed
            assert 2295 * original * 44032 >= 4131 * printed * 22016
            tests += 1
    return tests


def native_guard_bounds():
    n, types = cyclic_templates("successor")
    mask = (1 << n) - 1
    histogram = [0] * (n * len(types) + 1)
    for x in range(mask + 1):
        shifted = [((x >> d) | (x << (n - d))) & mask for d in range(9)]
        loss = (x & ~(shifted[1] | shifted[2])).bit_count()
        loss += sum((x & shifted[a] & shifted[a + b]).bit_count()
                    for a, b in product((2, 3, 4), repeat=2))
        histogram[loss] += 1
    total_rows = n * len(types)
    assert sum(i * c for i, c in enumerate(histogram)) == (1 << n) * total_rows // 8
    cutoff = (3 * total_rows + 31) // 32
    bad = sum(histogram[cutoff:])
    assert 29 * bad >= 1 << n
    floors = []
    for kind in ("successor", "linear"):
        n, types = cyclic_templates(kind)
        m = n * len(types)
        critical = n * sum(owner >= 0 for _, owner in types)
        h = (3 * m + 31) // 32
        for dec in (False, True):
            hs = thermal_table(dec)
            largest = max(hs)
            assert min(hs) == hs[0] and largest == hs[3]
            denom = hs[1] ** critical * hs[3] ** (m - critical)
            words = bad if kind == "successor" else 1 << n
            upper = words * hs[0] ** h * largest ** (m - h) * (largest / hs[0]) ** 2 / denom
            assert upper < F(1, 1024)
            floors.append((kind, dec, floor_log2(upper)))
    # Compare the exact mgf factors used for the two aggregate tail estimates.
    assert (1 + F(1, 1024)) ** 128 < 4 / (F(11, 4))
    assert F(1, 2) ** 5 * (F(58, 57)) ** 320 > F(11, 4) ** 2
    return bad, mask + 1, floors


if __name__ == "__main__":
    print("prefix support maxima, subsets and tiny labeled lifts", translated_layers(), flush=True)
    print("hypergeometric avoidances and attachment floors", negative_layer_bounds(), clause_budgets(), flush=True)
    print("fair high-loss words and two-bridge native upper log floors", native_guard_bounds(), flush=True)
