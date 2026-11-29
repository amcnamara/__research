"""Honest subset laws, literal clause-read amplitudes, and small-error extrapolation."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from honest_parity_restrictions_for_clause_search import (
    add, direct_moments, failure_polynomial, interpolation_nodes, multiply, phase_query_outputs,
    sample_partial_solution, sample_weighted, small_representations, subset_moment,
)
from zero_loss_moments_on_the_printed_five_row_source import lift_word, signed_blocks


def heawood():
    edges = [(i, 7+j) for i in range(7) for j in range(7) if (i-j) % 7 in (0, 1, 3)]
    scopes = [tuple(j+1 for j, edge in enumerate(edges) if v in edge) for v in range(14)]
    phases = [-1]+[1]*13
    rows = [sum(1 << (j-1) for j in scope) for scope in scopes]
    return scopes, rows, phases, signed_blocks(scopes, phases)


def expectation(poly, moments):
    return sum(c*moments.get(mask, 0) for mask, c in poly.items())


def evaluate(poly, word):
    return sum(c*(1-2*((mask & word).bit_count() & 1)) for mask, c in poly.items())


def honest_tables(rows, phases):
    m, limit = len(rows), 6
    small = small_representations(rows, phases, limit)
    assert len(small) == sum(comb(m, i) for i in range(limit+1)) == 6476
    assert [max(len(indices) for mask, (indices, _) in small.items() if mask.bit_count() <= d)
            for d in (3, 5, 7)] == [1, 3, 6]
    stats, full = Counter(), []
    for level in range(limit+1):
        direct = direct_moments(rows, phases, level)
        assert set(direct) <= set(small)
        for mask in small:
            assert direct.get(mask, 0) == subset_moment(small, mask, level, m)
            stats["independently summed subset characters"] += 1
        full.append(direct)
    omitted = {}
    for home in range(m):
        omitted[home] = []
        for level in range(limit+1):
            direct = direct_moments(rows, phases, level, home)
            for mask, (indices, _) in small.items():
                if mask.bit_count() <= 5 or home in indices and level == limit:
                    assert direct.get(mask, 0) == subset_moment(small, mask, level, m, home)
                    stats["row-omitted character comparisons"] += 1
            omitted[home].append(direct)
    return full, omitted, stats


def raw_signals_and_labels(source, mode, anchor):
    n = max(abs(l) for c in source for l in c)
    if mode == "raw":
        return [(1 << j, 1) for j in range(n)], source, list(range(len(source))), lambda word: word
    decorated = mode == "decorated"
    _, count, blocks = print_native(source, decorated)

    def lift(word):
        return lift_word(source, word, decorated, anchor, True)

    baseline = lift(0)
    differences = [lift(1 << i) ^ baseline for i in range(n)]
    signals = [(sum(1 << i for i, column in enumerate(differences) if column >> j & 1),
                1-2*(baseline >> j & 1)) for j in range(count)]
    assert all(mask.bit_count() <= 1 for mask, _ in signals)
    return signals, [row for block in blocks for row in block], [i for i, block in enumerate(blocks)
                                                                 for _ in block], lift


def clause_and_oracle_controls(scopes, phases, source, full, omitted):
    stats = Counter()
    rng = Random(55691)
    nodes, weights = interpolation_nodes(14, 6, 3)
    assert nodes == (0, 2, 4, 6) and weights == (-20, 70, -84, 35)
    positive_mass = sum(w for w in weights if w > 0)
    for mode, anchor in (("raw", 0), ("bare", 0), ("bare", 1), ("decorated", 0), ("decorated", 1)):
        signals, physical, blocks, lift = raw_signals_and_labels(source, mode, anchor)
        failures = [failure_polynomial(row, signals) for row in physical]
        by_home = {i: [] for i in range(len(scopes))}
        for home, scope in enumerate(scopes):
            selected = [j for j, parent in enumerate(blocks) if parent//4 == home]
            for assignment in range(8):
                word = sum((assignment >> k & 1) << (v-1) for k, v in enumerate(scope))
                actual = lift(word)
                for j in selected:
                    failed = all((actual >> (abs(l)-1) & 1) == int(l < 0) for l in physical[j])
                    assert evaluate(failures[j], word) == int(failed)
                    if (1-2*(assignment.bit_count() & 1)) == phases[home]:
                        assert not failed
                    stats["literal source and native parity-section rows"] += 1
            by_home[home] = [j for j in selected if failures[j]]
        variable = [j for j, (mask, _) in enumerate(signals) if mask]
        for _ in range(24):
            sites = rng.sample(variable, 4)
            choices = [rng.choice(by_home[home]) for home in rng.sample(range(len(scopes)), 4)]
            outputs = phase_query_outputs(sites, signals)
            total = {}
            for p in outputs:
                total = add(total, p)
            assert total == {0: 1}
            correct = [multiply(p, failures[j]) for p, j in zip(outputs, choices)]
            error = {0: 1}
            for j, weight in zip(choices, correct):
                assert all(mask.bit_count() <= 5 for mask in weight)
                home = blocks[j]//4
                for level in range(7):
                    assert expectation(weight, full[level]) == (
                        (1-Fraction(level, 14))*expectation(weight, omitted[home][level]))
                    stats["excluded-home polynomial identities"] += 1
                assert sum(w*expectation(weight, full[level]) for level, w in zip(nodes, weights)) == 0
                error = add(error, weight, -1)
            values = [expectation(error, full[level]) for level in nodes]
            assert sum(v*w for v, w in zip(values, weights)) == 1
            true_mean = sum(v*w for v, w in zip(values, weights) if w > 0)/positive_mass
            assert true_mean >= 1/positive_mass
            stats["interpolated one-query error laws"] += 1
            for _ in range(10):
                word = rng.getrandbits(21)
                actual = lift(word)
                probs = []
                for outcome in range(4):
                    sign_sum = sum((-1)**(((j & outcome).bit_count()+(actual >> site & 1)) & 1)
                                   for j, site in enumerate(sites))
                    prob = Fraction(sign_sum**2, 16)
                    assert prob == evaluate(outputs[outcome], word)
                    probs.append(prob)
                valid = [all((actual >> (abs(l)-1) & 1) == int(l < 0) for l in physical[j]) for j in choices]
                assert evaluate(error, word) == 1-sum(v*w for v, w in zip(valid, probs))
                stats["actual coherent outcome probabilities"] += 4
                stats["coherent calls with several positive outcomes"] += sum(bool(v) for v in probs) > 1
    assert stats["coherent calls with several positive outcomes"]
    return stats


def sampler_and_bounds(rows, phases):
    rng = Random(7610)
    stats = Counter()
    for limit in range(1, 8):
        for d in range(limit+1):
            for m in (limit+1, 2*limit+1, 31):
                nodes, weights = interpolation_nodes(m, limit, d)
                for k in range(d+1):
                    assert sum(w*comb(node, k) for node, w in zip(nodes, weights)) == comb(m, k)
                    stats["exact extrapolated binomial polynomials"] += 1
                if d:
                    step = nodes[1]-nodes[0]
                    assert sum(map(abs, weights)) <= Fraction(2*m, step)**d/factorial(d)
                    assert sum(map(abs, weights)) <= Fraction(12*m, limit)**d
                assert sum(weights) == 1
    nodes, weights = interpolation_nodes(14, 6, 3)
    for _ in range(128):
        level = sample_weighted(nodes, weights, rng)
        assert level in (2, 6)
        subset = rng.sample(range(14), level)
        word = sample_partial_solution(21, rows, phases, subset, rng)
        assert all((1-2*((word & rows[j]).bit_count() & 1)) == phases[j] for j in subset)
        stats["sampled honest hard-distribution assignments"] += 1
    # Exhaust the free random seed on smaller non-coordinate systems.
    class Seed:
        def __init__(self, seed):
            self.seed = seed

        def getrandbits(self, n):
            assert self.seed < 1 << n
            return self.seed

    for n, sample_rows in ((3, (3, 6)), (4, (3, 14, 5))):
        for signs in product((-1, 1), repeat=len(sample_rows)):
            for k in range(len(sample_rows)+1):
                for chosen in combinations(range(len(sample_rows)), k):
                    counts = Counter(sample_partial_solution(n, sample_rows, signs, chosen, Seed(seed))
                                     for seed in range(1 << n))
                    valid = {x for x in range(1 << n) if all(1-2*((x & sample_rows[j]).bit_count() & 1)
                                                               == signs[j] for j in chosen)}
                    assert set(counts) == valid and set(counts.values()) == {1 << k}
                    stats["uniform sampler preimages"] += sum(counts.values())
    return stats


if __name__ == "__main__":
    scopes, rows, phases, source = heawood()
    full, omitted, first = honest_tables(rows, phases)
    for result in (first, clause_and_oracle_controls(scopes, phases, source, full, omitted),
                   sampler_and_bounds(rows, phases)):
        print(", ".join(f"{count:,} {name}" for name, count in result.items()), flush=True)
