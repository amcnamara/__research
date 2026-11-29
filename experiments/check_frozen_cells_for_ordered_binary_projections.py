"""Finite uniqueness and minimum exception certificates for the regular signed cells."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_ordinary_clause_covers_at_five_row_junctions import low_loss_word
from check_paired_winding_at_native_junctions import minimum_word
from frozen_cells_for_ordered_binary_projections import (
    attach_guards, bounded_exception_order, critical_rows, cyclic_cells, cyclic_templates,
    peel_priority, repair_projection,
)
from ordinary_clause_covers_at_five_row_junctions import opposite_port_word, ordinary_cover
from two_literal_priorities_on_ordinary_covers import occurrences, priority_pairs, verified_word


def successor_exhaustion():
    n = 17
    full = (1 << n) - 1
    def rotate(x, distance):
        return ((x >> distance) | (x << (n - distance))) & full
    survive = 0
    minimum = 9 * n
    for x in range(1, full + 1):
        if x & ~(rotate(x, 1) | rotate(x, 2)):
            continue
        failures = sum((x & rotate(x, a) & rotate(x, a + b)).bit_count()
                       for a, b in product((2, 3, 4), repeat=2))
        minimum = min(minimum, failures)
        survive += 1
    assert (survive, minimum) == (3571, 28)
    return full, survive, minimum


def linear_uniqueness():
    n = 31
    cell = cyclic_cells(1)
    # Ignore a complete orbit of all-negative clauses. Translation can put any one at site 1.
    positive, negative = [], []
    for row in cell[:-n]:
        if all(v < 0 for v in row):
            negative.append(sum(1 << (-v - 1) for v in row))
        else:
            owner, = [-v for v in row if v < 0]
            a, b = [1 << (v - 1) for v in row if v > 0]
            positive.append((1 << (owner - 1), a, b))
    leaves = 0
    @cache
    def impossible(mask):
        nonlocal leaves
        if any(mask & triple == triple for triple in negative):
            leaves += 1
            return True
        for owner, a, b in positive:
            if mask & owner and not mask & (a | b):
                return impossible(mask | a) and impossible(mask | b)
        return False
    assert impossible(1)
    assert (len(positive), len(negative), impossible.cache_info().currsize, leaves) == (93, 31, 5290, 2548)
    return impossible.cache_info().currsize, leaves


def graph_checks(rows, degree=None):
    graph = nx.Graph()
    scopes = set()
    for j, row in enumerate(rows):
        scope = tuple(sorted(map(abs, row)))
        assert scope not in scopes and len(set(scope)) == 3
        scopes.add(scope)
        graph.add_edges_from((v, -1 - j) for v in scope)
    assert nx.is_connected(graph)
    if degree is not None:
        assert set(occurrences(rows).values()) == {degree}
    return nx.girth(graph)


def regular_controls(rng):
    bounds = []
    native = pairs_tested = 0
    for kind, optimum, degree in (("successor", 1, 30), ("linear", 8, 15)):
        size, _ = cyclic_templates(kind)
        cell = cyclic_cells(1, kind)
        zero = dict.fromkeys(occurrences(cell), 0)
        absent, rejected = bounded_exception_order(cell, zero, optimum - 1, 1)
        order, accepted = bounded_exception_order(cell, zero, optimum, 1)
        assert absent is None and order is not None
        _, edits = repair_projection(cell, zero, order)
        assert len(edits) == optimum
        bounds.append((kind, rejected, accepted, edits))
        for copies in (1, 2, 5):
            rows = cyclic_cells(copies, kind)
            n = size * copies
            assert graph_checks(rows, degree) == (4 if kind == "successor" else 6)
            if kind == "linear":
                pairs = [p for row in rows for p in combinations(sorted(map(abs, row)), 2)]
                assert len(set(pairs)) == len(pairs)
            zero = dict.fromkeys(occurrences(rows), 0)
            perm = tuple(c * size + v for c in range(copies) for v in order)
            binary, edits = repair_projection(rows, zero, perm)
            assert len(edits) == copies * optimum and verified_word(rows, binary) == zero
            all_removed, blocked = peel_priority(rows, zero, edits)
            assert not blocked and len(all_removed) == n
            assert not peel_priority(rows, zero)[0]
            for _ in range(8):
                perm = rng.sample(list(zero), n)
                assert verified_word(rows, priority_pairs(rows, perm)) is None
                _, changed = repair_projection(rows, zero, perm)
                assert len(changed) >= copies * optimum
                pairs_tested += len(rows)
            # Check a gauge rotation and an unrelated numerical labeling in both native printers.
            labels = rng.sample(range(2, 3 * n + 2), n)
            mapping = {v: labels[v - 1] * rng.choice((-1, 1)) for v in zero}
            rotated = [tuple(mapping[abs(v)] * (1 if v > 0 else -1) for v in row) for row in reversed(rows)]
            planted = {abs(v): int(v < 0) for v in mapping.values()}
            for dec in (False, True):
                native += minimum_word(rotated, planted, dec)
    return bounds, pairs_tested, native


def peeling_control(rng):
    checked = 0
    for n in (3, 4, 5):
        for _ in range(10):
            rows = []
            for scope in combinations(range(1, n + 1), 3):
                owner = rng.randrange(4)
                rows.append(tuple(-v if owner == 3 or j == owner else v for j, v in enumerate(scope)))
            zero = dict.fromkeys(occurrences(rows), 0)
            best = {}
            for order in permutations(zero):
                _, edits = repair_projection(rows, zero, order)
                first = order[0]
                best[first] = min(best.get(first, len(rows)), len(edits))
                assert not peel_priority(rows, zero, edits)[1]
                checked += 1
            for first, optimum in best.items():
                order, _ = bounded_exception_order(rows, zero, optimum, first)
                assert len(repair_projection(rows, zero, order)[1]) == optimum
                if optimum:
                    assert bounded_exception_order(rows, zero, optimum - 1, first)[0] is None
    return checked


def attachments():
    guard = cyclic_cells(1)
    base = cyclic_cells(10)
    attached, regions = attach_guards(base, guard)
    assert len(regions) == 1 and len(attached) == 1706
    assert graph_checks(base) == graph_checks(attached) == 6
    assert F(2295, 22016) * F(9, 10) - F(3, 32) == F(3, 44032)
    assert 31 - 21 * len(guard) + 518 < -10
    control = []
    for planted in (True, False):
        base = ordinary_cover(32, 2, planted)
        rows, regions = attach_guards(base, guard, 6)
        old = opposite_port_word(base) if planted else low_loss_word(2)
        word = dict.fromkeys(occurrences(rows), 0) | old
        loss = direct_loss(rows, word)
        assert loss == direct_loss(base, old) == (0 if planted else 1792)
        assert len(regions) == 6 and len(rows) == 17320 and 2 * 831 * 32 > 3 * len(rows)
        assert all(direct_loss(local, word) == 0 for local in regions)
        for dec in (False, True):
            printed = minimum_word(rows, word, dec)
            control.append((planted, dec, loss, printed))
    return control


def lift_bounds():
    # Exact finite small-set estimates underlying the fixed-girth construction.
    # For a fixed W and some head-to-child choices, sampling without replacement
    # costs at most (w/n)^m, even when different heads use the same permutation.
    checks = 0
    for n in range(8, 41):
        for w in range(1, n // 4 + 1):
            for m in range(w + 1):
                actual = F(comb(w, m), comb(n, m))
                assert actual <= F(w, n) ** m
                checks += 1
    assert F(3 * 2 ** 8, 4 ** 7) < F(1, 20)
    assert F(3 * 2 ** 12, 24 ** 3) == F(8, 9)
    assert F(47, 64) > F(7, 10) and F(27, 10) ** 7 > 2 ** 10
    assert F(4, 25 * 56 * 21) == F(1, 7350)
    lifts = 0
    for n in range(2, 6):
        first = second = overlapping = 0
        avoided = [0] * (n + 1)
        perms = tuple(permutations(range(n)))
        for pi, sigma in product(perms, repeat=2):
            pairs = sum((pi[i] == i) + (sigma[i] == i) + (pi[i] == sigma[i]) for i in range(n))
            first += pairs
            second += pairs * (pairs - 1)
            overlapping += 6 * sum(pi[i] == sigma[i] == i for i in range(n))
            for w in range(1, n + 1):
                avoided[w] += all(pi[i] >= w or sigma[i] >= w for i in range(w))
        count = factorial(n) ** 2
        assert (first, second, n * overlapping) == (3 * count, 9 * count, 6 * count)
        assert all(F(avoided[w], count) <= (1 - F(w, n) ** 2) ** w for w in range(1, n + 1))
        lifts += count
    return checks, lifts


if __name__ == "__main__":
    rng = Random(2701)
    print("17-bit exhaustion and surviving negative losses", successor_exhaustion(), flush=True)
    print("31-site uniqueness search states and terminal contradictions", linear_uniqueness(), flush=True)
    print("exhaustive peeling orders and permutation bounds", peeling_control(rng), lift_bounds(), flush=True)
    print("exception budgets, projected rows and native rows", regular_controls(rng), flush=True)
    print("gap attachments, source losses and native rows", attachments(), flush=True)
