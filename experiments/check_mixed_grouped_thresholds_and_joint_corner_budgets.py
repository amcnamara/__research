"""Replay literal grouped kernels, complete cost histograms, and both native verifiers."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod
from random import Random

from check_local_word_lists_at_balanced_pivots import signed_path
from check_passing_native_words_at_positive_component_ceilings import paired_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from grouped_pivot_thresholds import GroupedThreshold
from sampling_joint_loss_budgets_on_named_corner_cells import (
    JointCornerBudgets, histogram, native_joint_draw, near_count, optimal_split_counts, optimum_count,
)


def bicycle(names, root):
    pairs = signed_path(3, root, root+1, True)+signed_path(3, root, root+3, False)
    return [(p, a, b) for p, (a, b) in zip(names, pairs)]


def kernel_law(event):
    out = Counter()
    n = len(event.order)
    masses = [prod(q if z >> i & 1 else 1-q for i, q in enumerate(event.q)) for z in range(1 << n)]
    transitions = 0
    for z, mass in enumerate(masses):
        if event.costs[z] <= event.ceiling:
            continue
        word = {p: z >> i & 1 for i, p in enumerate(event.order)}
        costs, _ = event.complete(word)
        assert costs == event.costs[z]
        partial = {z: mass/event.mass}
        for i, (_, keep) in enumerate(event.retentions(word)):
            nxt = Counter()
            for w, prob in partial.items():
                if keep:
                    nxt[w] += prob*keep
                if keep < 1:
                    nxt[w ^ (1 << i)] += prob*(1-keep)
            partial = nxt
        for w, prob in partial.items():
            out[w] += prob
            transitions += 1
    assert [out[w] for w in range(1 << n)] == masses
    return transitions, len(masses)


def signed_oracles():
    first = [bicycle([1, 2, 3, 4, 5, 6], 100), bicycle([-1, 7, 8, 9, 10, 11], 110)]
    second = [bicycle([1, 12, 13, 14, 15, 16], 120), bicycle([-1, 17, 18, 19, 20, 21], 130)]
    prior = dict.fromkeys(range(1, 22), F(1, 2))
    order = list(range(1, 12))
    a = GroupedThreshold(first, 0, prior, order)
    b = GroupedThreshold(second, 0, prior, [1, *range(12, 22)])
    assert a.mass == b.mass == F(1, 32) and a.levels[1] == (a.mass, a.mass)
    assert {(1, 0), (1, 1)} <= a.increases and not any(p == 1 for p, _ in a.flips_into)
    assert not a.adjacent(b)
    late = GroupedThreshold(first, 0, prior, order[1:]+[1])
    assert {(1, 0), (1, 1)} <= late.flips_into and late.adjacent(b)
    for z, cost in enumerate(a.costs):
        word = {p: z >> (p-1) & 1 for p in order}
        reference = sum(all(word[abs(p)] == (p < 0) for p, _, _ in block) for block in first)
        literal, full = a.complete(word)
        assert cost == reference == literal == literal_score(first[0]+first[1], full)
    extra = [bicycle([1, 2, 3, 4, 5, 6], 140)]
    skew = {p: F(1+p % 5, 7) for p in prior}
    positive = GroupedThreshold(first+extra, 1, skew, [3, 5, 1, 11, 2, 8, 9, 7, 6, 10, 4])
    mixed = GroupedThreshold(first, 0, skew, order[1:]+[1])
    pair = [bicycle([1, 2, 3, 4, 5, 6], 150), bicycle([-1, -2, 7, 8, 9, 10], 160)]
    joint = GroupedThreshold(pair, 0, prior, list(range(1, 11)))
    assert joint.mass == F(1, 32) and joint.levels[1] == (joint.mass, joint.mass)
    assert joint.levels[2] == (F(1, 16), 0, 0, F(1, 16))
    assert sum(joint.levels[2][::2]) == sum(joint.levels[2][1::2])
    assert not any(p == 1 for p, _ in joint.flips_into) and {(2, 0), (2, 1)} <= joint.flips_into
    totals = [kernel_law(e) for e in (a, late, positive, mixed, joint)]
    rng = Random(7519)
    repairs = native = 0
    for z in range(128):
        word = {p: rng.randrange(2) for p in prior}
        word[1] = z % 2
        # Put both disjoint groups on an actual failed input in either common fiber.
        for group in (first[z % 2], second[z % 2]):
            for p, _, _ in group:
                word[abs(p)] = int(p < 0)
        saved = word[1]
        for e in (a, b):
            while e.complete(word)[0]:
                e.resample(word, rng)
                repairs += 1
            assert word[1] == saved
        for e, rows in ((a, first), (b, second)):
            loss, full = e.complete(word)
            assert loss == literal_score(rows[0]+rows[1], full) == 0
            native += 12
    return tuple(map(sum, zip(*totals))), repairs, native


@cache
def sparse_minimum(dense):
    counts = Counter()
    for spare in product(range(3), repeat=4):
        counts[min(c+n for c, n in zip(dense, spare))] += prod(comb(2, n) for n in spare)
    return counts


def independent_full_histogram():
    # All 2^16 dense assignments, with all 2^8 sparse assignments summed exactly.
    literal = Counter()
    for z in range(1 << 16):
        rows = sorted(((z >> (4*i)) & 15).bit_count() for i in range(4))
        smallest = min(4-(z & (0x1111 << b)).bit_count() for b in range(4))
        for pos, ways in sparse_minimum(tuple(rows)).items():
            literal[pos+smallest] += ways
    assert literal == histogram(1).counts and sum(literal.values()) == 1 << 24
    for q in (1, 2):
        table = histogram(q)
        assert sum(table.counts.values()) == 1 << (24*q)
        layers = Counter()
        for (r, _), ways in table.ends[q]:
            layers[r] += ways
        assert tuple(layers[r] for r in range(q+1)) == optimal_split_counts(q)
        for h in range(q):
            assert near_count(q, h) == sum(w for k, w in table.counts.items() if k <= q+h)
    for q in (1, 2, 4, 32, 96):
        assert optimum_count(q)*8 > 7*(16 << (16*q))
        assert min(optimal_split_counts(q)) >= 1 << (15*q)
    layers = optimal_split_counts(32)
    peak = F(max(layers), sum(layers))
    assert max(layers) == layers[16] and peak < F(7, 50)
    return sorted(literal.items()), near_count(2, 1), float(peak)


def native_controls():
    rng = Random(569313)
    clauses = physical = total_draws = 0
    for k, q in ((2, 1), (3, 2), (1, 32)):
        rows, _ = transformed(paired_rows(k, q), rng)
        source = JointCornerBudgets(rows)
        assert source.minimum == 15*q*k and source.pivot_count(source.minimum) == optimum_count(q)**k
        assert source.pivot_count(source.minimum-1) == 0
        if q < 32:
            table = histogram(q).counts
            for slack in range(4*k+1):
                budget = source.minimum+15*slack+7
                exact = sum(prod(table[n] for n in ns) for ns in product(table, repeat=k)
                            if 15*sum(ns) <= budget)
                assert source.pivot_count(budget) == exact
            costs = []
            for i in range(32):
                sample = source.draw(source.minimum+15*(i % 4), rng)
                assert literal_score(rows, sample.word) == sample.loss <= source.minimum+15*(i % 4)
                costs.append(sample.loss)
                clauses += len(rows)
                total_draws += 1
            assert max(costs) > min(costs)
        for h in (0, 1, q//2, q):
            for _ in range(4):
                result = source.draw_local([h]*k, rng)
                assert literal_score(rows, result.word) == result.loss <= source.minimum+15*h*k
                clauses += len(rows)
                total_draws += 1
        if q == 1:
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                printed, _ = transformed([r for block in blocks for r in block], rng)
                for h in (0, 1, 3):
                    budget = source.minimum+15*h
                    result = native_joint_draw(printed, budget, rng)
                    assert source.minimum <= result.loss == literal_score(printed, result.word) <= budget
                    assert result.loss < F(3, 32)*len(rows)
                    physical += len(printed)
    # At q=32 every verifier allocation at the exact optimum leaves an opposed failing pair.
    for n in (128, 192):
        tail = F(sum(comb(n, j) for j in range(33)), 2**n)
        assert 1-(1-tail)**4 < F(1, 2)
    return total_draws, clauses, physical


if __name__ == "__main__":
    print("Two-sided oracle transitions and atoms, repairs and literal scores", signed_oracles(), flush=True)
    print("Independent complete histogram and near-optimal count", independent_full_histogram(), flush=True)
    print("Joint draws and scored ordinary and native clauses", native_controls(), flush=True)
