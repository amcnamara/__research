"""Four-type violation probabilities, robust shell bounds and the actual four affine phases."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_weak_filter_on_the_original_marked_sat_lift import DEGREE, log_interval
from equality_sign_queries import rank


def type_enumeration():
    tuples = list(product(range(4), repeat=4))
    sums = [a^b^c^d for a, b, c, d in tuples]
    tables = terms = 0
    for denominator in range(1, 9):
        for i in range(denominator+1):
            for j in range(denominator-i+1):
                for k in range(denominator-i-j+1):
                    counts = (i, j, k, denominator-i-j-k)
                    d = sum((-1)**(t & 1)*v for t, v in enumerate(counts))
                    y = sum((-1)**(t >> 1)*v for t, v in enumerate(counts))
                    z = sum((-1)**(t.bit_count())*v for t, v in enumerate(counts))
                    bad = sum(prod(counts[t] for t in slots) for slots, parity in zip(tuples, sums)
                              if parity == 2)
                    assert 4*bad == denominator**4 + d**4-y**4-z**4
                    tables += 1
                    terms += len(tuples)
    return tables, terms


def robust_margins():
    a = 1-PENALTY
    ln2 = log_interval(F(2))[1]
    small = (2*sum(F(3, 4)**j for j in range(4)) - 8*F(27, 100)**3)/4
    assert small > F(5, 4)
    gamma = (1-2*F(3, 4)**4)/4
    first = a*DEGREE*F(5, 4)/8 - 1-19*ln2
    second = a*DEGREE*gamma/8 - F(3, 2)*ln2
    assert first > 8 and second > F(3, 5)
    # The separate unmarked comparison used for the passive rank lower bound.
    passive_odd = (1-F(98, 100)**4)/2
    assert passive_odd*DEGREE/32 - 14*ln2 > 4000
    return float(small), float(first), float(second)


def finite_kernels():
    strong = translated = removed = 0
    rng = Random(3414)
    for n in range(6, 10):
        all_ones = (1 << n)-1
        masks = [sum(1 << j for j in row) for row in combinations(range(n), 4)]
        for d in range(1 << n):
            if not 3 <= d.bit_count() <= n-3:
                continue
            modes = {0, all_ones, d, all_ones^d}
            eligible = [a for a in masks if not (a & d).bit_count() % 2]
            assert rank(eligible) == n-2
            assert all(not (a & y).bit_count() % 2 for y in modes for a in eligible)
            strong += 1
            for _ in range(4):
                sample = rng.sample(eligible, rng.randrange(len(eligible)+1))
                fiber = {y for y in range(1 << n) if all(not (a & y).bit_count() % 2 for a in sample)}
                for mode in modes:
                    assert {y^mode for y in fiber} == fiber
                    translated += len(fiber)
                if not sample:
                    continue
                discarded = rng.choice(sample)
                for y in range(1 << n):
                    old = sum((a & y).bit_count() % 2 for a in sample)
                    new = sum((a & y).bit_count() % 2 for a in sample if a != discarded)
                    assert 0 <= old-new <= 1 and (old < 2 or new > 0)
                    removed += 1
    return strong, translated, removed


def linear_cells(cells=2):
    """Two pivots meet at one exterior site, and every pivot has four active and 56 other slots."""
    stars = {}
    active = set()
    next_site = 1
    for cell in range(cells):
        for i in range(61):
            stars[cell, i] = []
        for i, j in combinations(range(61), 2):
            is_active = min(j-i, 61+i-j) in (1, 2)
            if is_active:
                active.add(next_site)
            stars[cell, i].append(next_site)
            stars[cell, j].append(next_site)
            next_site += 1
    return stars, active


def true_girth_and_switches():
    stars, active = linear_cells()
    rng = Random(96572)
    for star in stars.values():
        rng.shuffle(star)
        star.sort(key=lambda v: v not in active)
        assert len(set(star)) == 60 and sum(v in active for v in star) == 4
    position = {(0, 0): 0, (1, 1): 1}
    (p, i), (q, j) = position.items()
    stars[p][i], stars[q][j] = stars[q][j], stars[p][i]
    graph = nx.Graph()
    actual = nx.Graph()
    for pivot, slots in stars.items():
        graph.add_edges_from((pivot, v) for v in slots)
        for row in range(30):
            factor = (*pivot, row)
            actual.add_edges_from([(pivot, factor), (slots[2*row], factor), (slots[2*row+1], factor)])
    assert nx.is_connected(graph) and nx.is_connected(actual)
    assert set(Counter(v for star in stars.values() for v in star).values()) == {2}
    # In a simple bipartite graph, absence of any repeated pair excludes every cycle below six.
    shared = Counter(tuple(sorted(pair)) for star in stars.values() for pair in combinations(star, 2))
    assert max(shared.values()) == 1
    raw_pairs = Counter(frozenset(pair) for node in actual if isinstance(node, tuple) and len(node) == 3
                        for pair in combinations(actual[node], 2))
    assert max(raw_pairs.values()) == 1
    return len(stars), len(shared), len(raw_pairs)


if __name__ == "__main__":
    print("Four-type distributions and literal tuples", type_enumeration(), flush=True)
    print("Small-shell coefficient and the two retained entropy margins", robust_margins(), flush=True)
    print("Full phase kernels, translated words and deleted-row inequalities", finite_kernels(), flush=True)
    print("Joined 60-site pivots, distinct exterior pairs and original factor pairs", true_girth_and_switches())
