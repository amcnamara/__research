"""Measure the literal old occurrence law that puts two positive-cost centers on opposite sides."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from random import Random

import networkx as nx

from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from ordinary_sat_from_five_neighbor_conflict_components import component_literals
from optimized_pivot_prices_for_odd_sat_characters import FAIL_START, PASS_END
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import optimized_old_word
from punctured_sat_gates_at_two_underpriced_conflict_roots import gated_roots


SCALE = 12_000_000_000
BASE_ROWS = 51_110


def neutral_count(u):
    """Choose M=51110+25L just above u/SCALE."""
    if u < 2**50:
        raise ValueError("this quantitative range starts at 2^50")
    return (u-BASE_ROWS*SCALE+25*SCALE-1)//(25*SCALE)


def repeated_old(copies, neutral):
    base, _ = gated_roots()
    distinct = sorted({abs(x) for row in base for x in row})
    requests = []
    last = 0
    for _ in range(copies):
        names = {v: last+i+1 for i, v in enumerate(distinct)}
        requests.extend(tuple(names[abs(x)] if x > 0 else -names[abs(x)] for x in row) for row in base)
        last += len(distinct)
        for _ in range(neutral):
            requests.append(tuple(range(last+1, last+6)))
            last += 5
    return regularize_pair_requests(requests).rows


def bounds():
    # The analytic inequalities cover each whole interval between successive rounding breakpoints.
    assert 3*SCALE < PASS_END
    assert Fraction(4*SCALE*2**50, 2**50+25*SCALE) > FAIL_START
    thresholds = {2**50, 2**50+1, 2**60, 10**50}
    for j in (1709, 1710, 2752, 11601, 10**8):
        middle = SCALE*(BASE_ROWS+25*j)
        thresholds.update((middle-1, middle, middle+1))
    for u in thresholds:
        n = BASE_ROWS+25*neutral_count(u)
        assert SCALE*(n-25) < u <= SCALE*n
        assert 3*u <= PASS_END*n and 4*u >= FAIL_START*n
    return len(thresholds)


def actual_law():
    u, k = 2**50, 2
    neutral = neutral_count(u)
    old = repeated_old(k, neutral)
    m = BASE_ROWS+25*neutral
    assert len(old) == k*m
    counts = Counter(old)
    scopes = Counter(tuple(sorted(map(abs, row))) for row in old)
    indexed = Counter(abs(lit) for row in old for lit in row)
    signed = Counter(lit for row in old for lit in row)
    assert len(counts) == len(old) == len(scopes)
    assert set(indexed.values()) == {5} and all(signed[v] and signed[-v] for v in indexed)
    source = ConflictTreeSource(counts)
    for prior, expected in ((False, 3*k), (True, 4*k)):
        word = optimized_old_word(counts, prior=prior)
        failures = [row for row in old if all(word[abs(lit)] == (lit < 0) for lit in row)]
        assert len(failures) == source.cost(word) == expected
        rate = Fraction(u*len(failures), len(old))
        assert rate <= PASS_END if not prior else rate >= FAIL_START
        print("prior, copies, neutral cells per copy, distinct signed scopes, failed literal rows, uv:",
              prior, k, neutral, len(old), len(failures), rate, flush=True)


def renamings():
    required = (0, 1, 3, 4)
    for images in permutations(range(6)):
        graph = nx.Graph()
        graph.add_nodes_from(range(6))
        graph.add_edges_from((images[i], images[j]) for i in range(3) for j in range(3, 6) if (i, j) != (2, 5))
        labels, side, last = component_literals(graph, 0, allow_residual=True)
        possible = []
        for word in range(1 << last):
            def truth(lit):
                return (word >> (abs(lit)-1) & 1) ^ (lit < 0)
            missing = sum(not truth(labels[images[i]]) for i in required)
            broken = sum(not any(map(truth, row)) for row in side)
            possible.append((missing+broken, missing))
        assert min(p for p, _ in possible) == 1 and all(k == 0 for p, k in possible if p == 1)
    old = repeated_old(1, 0)
    rng = Random(19423)
    names = sorted({abs(lit) for row in old for lit in row})
    targets = rng.sample(names, len(names))
    signed = {v: target if rng.randrange(2) else -target for v, target in zip(names, targets, strict=True)}
    rows = [tuple(signed[abs(lit)] if lit > 0 else -signed[abs(lit)] for lit in row) for row in old]
    rng.shuffle(rows)
    costs = []
    for prior in (False, True):
        word = optimized_old_word(Counter(rows), prior=prior)
        costs.append(sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in rows))
    assert costs == [3, 4]
    print("local permutations and full gauged old clause losses:", 720, len(rows), costs, flush=True)


if __name__ == "__main__":
    print("integer rounding and parent price checks:", bounds(), flush=True)
    actual_law()
    renamings()
