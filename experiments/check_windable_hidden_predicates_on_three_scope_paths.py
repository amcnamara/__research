"""Exact winding and rectangle-cover tests for hidden predicates on a three-scope path."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from random import Random

from adaptive_internal_pins_on_winding_paths import AdaptivePathWinding
from check_adaptive_internal_pins_on_winding_paths import clauses_for, full_check, tile_layout
from check_affine_xor_path_evidence import direct_loss
from check_paired_winding_at_native_junctions import ratio_floor
from paired_winding_at_native_junctions import native_signature
from three_junction_winding_on_five_external_bits import (
    five_cone, five_orbits, path_terms, pinned_product_rows,
)
from winding_at_signed_five_row_junctions import COLD, thermal_table


# Lexicographic bit order (a,b,u), (u,c,v), (v,d,e).
MATCHED = ((0, 2, 4), (5,), (0, 1, 2))
NONCOORDINATE = ((1, 3, 7), (0, 2, 4, 5, 7), (0, 1, 2, 5, 7, 7))
ALLOWED = (1, 2, 3, 4, 5, 8)
PACKING = (1, 2, 3)  # hidden assignments 01, 10, 11


def counts_for(corners, power, uniform):
    return tuple(power*corners.count(i) + uniform for i in range(8))


def hidden_terms(corners, power, decorated, matched=False):
    hs = thermal_table(decorated, COLD)
    signatures = []
    for scope in corners:
        stripped, _ = native_signature(counts_for(scope, power, 0), hs)
        if matched:
            # NO adds one complete eight-corner batch per original clause.
            uniform = len(scope) if power == 1 else 0
            counts = counts_for(scope, power, uniform)
            assert sum(counts) == 9*len(scope)
            actual, _ = native_signature(counts, hs)
            assert actual == stripped
        signatures.append(stripped)
    return path_terms(*signatures, (None, None))


def test_predicate(terms, mask):
    """An exact proper obstruction, a full-cone obstruction, or a checked decomposition."""
    values = [sum(a for j, a in enumerate(row) if mask >> j & 1) for row in terms]
    scale = gcd(*values)
    values = [x//scale for x in values]
    for difference, indices in pinned_product_rows():
        row = [values[i]*values[i ^ difference] for i in indices]
        top = max(row)
        rest = sum(row)-top
        if top > rest:
            return "proper", difference, indices[row.index(top)], ratio_floor(top, rest)
    products = tuple(values[i]*values[31 ^ i] for i in range(16))
    weights, separating = five_cone(products)
    rays = five_orbits()
    if weights is None:
        assert sum(u*v for u, v in zip(products, separating)) > 0
        assert all(sum(separating[j] for j in ray) <= 0 for ray in rays)
        return "full", separating
    assert all(w > 0 for w in weights.values())
    for j, value in enumerate(products):
        assert sum(w for i, w in weights.items() if j in rays[i]) == value
    return "pass", len(weights)


def matched_controls():
    diagnostics = Counter()
    full_ray_weights = 0
    for power, decorated in product((1, 9), (False, True)):
        terms = hidden_terms(MATCHED, power, decorated, matched=True)
        reports = {mask: test_predicate(terms, mask) for mask in range(1, 16)}
        assert tuple(mask for mask, result in reports.items() if result[0] == "pass") == ALLOWED
        diagnostics.update(row[0] for row in reports.values())
        full_ray_weights += sum(row[1] for row in reports.values() if row[0] == "pass")
        assert reports[15][:3] == ("proper", 7, 3)
        assert reports[15][3] == {(1, False): 248, (1, True): 247,
                                  (9, False): 2248, (9, True): 2247}[power, decorated]
    assert diagnostics == {"pass": 24, "proper": 36}

    # The common all-ones word passes all seven base rows and realizes the
    # unavoidable one lost row per uniform batch on the matched NO printing.
    losses = []
    for power, uniform in ((9, False), (1, True)):
        loss_table = []
        for a, b, c, d, e, u, v in product((0, 1), repeat=7):
            local = (4*a+2*b+u, 4*u+2*c+v, 4*v+2*d+e)
            loss_table.append(sum(power*scope.count(x) + (len(scope) if uniform else 0)
                                  for scope, x in zip(MATCHED, local)))
        assert min(loss_table) == loss_table[-1]
        losses.append(loss_table[-1])
    assert losses == [0, 7]
    return diagnostics, full_ray_weights


def cover_controls():
    # The admissible indicators split the four unit coordinates into equations
    # l8=1, l2+l3=1, l4+l5=1, l1+l3+l5=1.
    partitions = []
    for m in range(1, 4):
        for blocks in combinations(ALLOWED, m):
            if all(sum(mask >> h & 1 for mask in blocks) == 1 for h in range(4)):
                partitions.append(blocks)
    assert partitions == [(2, 5, 8), (3, 4, 8)]
    weights = dict(zip(ALLOWED, map(Fraction, (0, '1/2', '1/2', '1/2', '1/2', 1))))
    assert sum(weights.values()) == 3
    products_checked = 0
    for k in (1, 2, 3):
        cover = Counter()
        packing_hits = Counter()
        for rect in product(ALLOWED, repeat=k):
            choices = [[h for h in range(4) if mask >> h & 1] for mask in rect]
            mass = prod(weights[mask] for mask in rect)
            for point in product(*choices):
                cover[point] += mass
            packed = prod(sum(h in PACKING for h in opts) for opts in choices)
            assert packed <= 1
            packing_hits[packed] += 1
            products_checked += 1
        assert len(cover) == 4**k and set(cover.values()) == {1}
        assert (sum(weights.values()))**k == len(PACKING)**k
        assert sum(packing_hits.values()) == len(ALLOWED)**k
    return len(partitions), products_checked


def noncoordinate_controls():
    # Found in 90 trials with Random(43901); the fixed fourteen rows suffice to replay.
    # The singleton mask 4 separates 10 from {00,01,11}. Both coordinate partitions
    # leave a bad table and both also have a successful one-pin branch.
    rng = Random(430518)
    predicate_tests = full_draws = exterior_words = named_sizes = printed_rows = 0
    for decorated in (False, True):
        terms = hidden_terms(NONCOORDINATE, 1, decorated)
        allowed = [mask for mask in range(1, 16) if test_predicate(terms, mask)[0] == "pass"]
        assert allowed == [1, 2, 3, 4, 8, 10, 11]
        assert [(a, b) for a, b in combinations(allowed, 2) if (a ^ b) == 15] == [(4, 11)]
        predicate_tests += 15

        for k in (1, 14):
            tiles = tile_layout(k)
            rows, centers = clauses_for(tiles, NONCOORDINATE)
            for predicates, size in ((False, 3), (True, 2)):
                model = AdaptivePathWinding(rows, decorated, centers=centers, local_predicates=predicates)
                assert model.sectors == size**k
                if predicates:
                    assert all(len(sectors) == 2 for sectors in model.hidden_sectors)
                    for path, sectors in zip(model.paths, model.hidden_sectors, strict=True):
                        masks = [mask for mask, _ in sectors]
                        assert masks[0] & masks[1] == 0 and masks[0] | masks[1] == 15
                        assert sorted(mask.bit_count() for mask in masks) == [1, 3]
                        for i, (bits, full) in enumerate(path.table.items()):
                            assert sum(table[bits] for _, table in sectors) == full
                            for mask, table in sectors:
                                assert table[bits] == sum(w for j, w in enumerate(path.terms[i])
                                                          if mask >> j & 1)
                if k == 1:
                    exteriors, names, scores = full_check(model, rows, rng)
                    exterior_words += exteriors
                    named_sizes += names
                    printed_rows += scores
                    full_draws += 1
    return predicate_tests, full_draws, exterior_words, named_sizes, printed_rows


def noncoordinate_promises():
    tiles = tile_layout(1)
    scopes = [tuple(sorted(scope)) for scope in tiles[0]]
    sites = sorted(set().union(*scopes))
    far_bit = tiles[0][1][2]
    witness = {v: int(v == far_bit) for v in sites}
    rng = Random(430519)
    controls = candidates = names = printed = 0
    for power, minimum in ((9, 0), (1, 14)):
        rows, centers = clauses_for(tiles, NONCOORDINATE, power, uniform=(power == 1))
        multiplicities = Counter(tuple(sorted(abs(v) for v in row)) for row in rows)
        assert len(rows) == 126 and tuple(multiplicities.values()) == (27, 45, 54)
        assert set(multiplicities) == set(scopes)
        losses = [direct_loss(rows, dict(zip(sites, w))) for w in product((0, 1), repeat=7)]
        assert direct_loss(rows, witness) == min(losses) == minimum
        assert losses.count(minimum) == 17
        candidates += len(losses)
        for decorated in (False, True):
            tree = AdaptivePathWinding(rows, decorated, centers=centers)
            predicates = AdaptivePathWinding(rows, decorated, centers=centers, local_predicates=True)
            assert tree.sectors == 3 and predicates.sectors == 2
            sectors, = predicates.hidden_sectors
            masks = sorted(mask for mask, _ in sectors)
            assert masks == [4, 11]
            _, size, score = full_check(predicates, rows, rng)
            names += size
            printed += score
            controls += 1
    return candidates, controls, names, printed


if __name__ == "__main__":
    results, terms = matched_controls()
    partitions, rectangles = cover_controls()
    print(f"{sum(results.values())} matched predicate tables, {results['pass']} cone passes with "
          f"{terms} positive ray weights, {results['proper']} proper obstructions, "
          f"{partitions} minimum partitions, {rectangles} rectangle packing checks")
    tests, draws, words, sizes, scored = noncoordinate_controls()
    print(f"{tests} noncoordinate tests, {draws} printed normalizers and draws, "
          f"{words} exterior words, {sizes} named outputs and {scored} scored printed rows. "
          f"Connected 14-tile sector counts {2**14} and {3**14}.")
    candidates, controls, names, printed = noncoordinate_promises()
    print(f"Matched 126-row noncoordinate pair: {candidates} source words, "
          f"{controls} full normalizers and draws, {names} named outputs, {printed} printed rows.")
