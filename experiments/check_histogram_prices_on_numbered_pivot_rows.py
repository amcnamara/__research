"""Compare the sharp histogram price to actual signed original and native words."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from scoring_pivot_words_from_comparison_histograms import (
    BANKS, comparison_count, histogram_bound, printed_histogram_word, score_histogram,
)


def requests(pivot_neg, truths):
    # Solve the actual odd triple for each of its two possible raw pivot values.
    return [next(bit for bit in (0, 1) if ((bit ^ pivot_neg) + a + b) % 2 == 1)
            for a, b in truths]


def truth_pairs(equal, false, negative_bank):
    return ([(0, 0)] * false + [(1, 1)] * (equal - false)
            + [(1, 0) if negative_bank else (0, 1)] * (15 - equal))


def finite_prices():
    costs = defaultdict(set)
    cases = comparisons = 0
    for i, j in product(range(16), repeat=2):
        pos = requests(False, truth_pairs(i, 0, False))
        neg = requests(True, truth_pairs(j, 0, True))
        count = sum(a != b for a in pos for b in neg)
        assert count == comparison_count(i, j)
        comparisons += 225
        for u, v in product(range(i + 1), range(j + 1)):
            costs[count].add((min(u, v), min(i - u, j - v)))
            cases += 1
    assert len(costs) == len(BANKS) == 66
    for c, outcomes in costs.items():
        b = BANKS[c][0]
        assert max(a + f for a, f in outcomes) == b
        assert all((k, b - k) in outcomes for k in range(b + 1))
        assert 137 * b <= 11 * c <= 137 * b + 420
    assert max(c for c in costs if BANKS[c][0] <= 5) == 100
    for c, d in product(costs, repeat=2):
        best = max(min(a + x, f + y) for a, f in costs[c] for x, y in costs[d])
        assert best == histogram_bound([c, d])
    return cases, comparisons, len(costs) ** 2


def corrupted_reports():
    cases = 0
    for report in ([], [100], [95, 105, 100], [88, 225, 100, 95, 100, 0]):
        for e in range(len(report) + 1):
            best = max(histogram_bound(225 if idx in changed else c
                                       for idx, c in enumerate(report))
                       for changed in combinations(range(len(report)), e))
            assert best == histogram_bound(report, e)
            cases += 1
    assert histogram_bound([100] * 16, 1) == 45
    assert histogram_bound([100, 1, 105], 1) == (5 + 15 + 7) // 2
    assert histogram_bound([100, 1, 105], 2) == (15 + 15 + 7) // 2
    try:
        histogram_bound([100, 1, 105])
    except ValueError:
        pass
    else:
        raise AssertionError("one count known to be impossible needs one corrupted entry")
    assert 32 * histogram_bound([100] * 17, 1) < 3 * 30 * 17
    assert Fraction(11 * 225, 2 * 137 * 30) * Fraction(137, 440) == Fraction(3, 32)
    assert Fraction(337, 1100) + Fraction(1, 200) == Fraction(137, 440)
    hull = [88] * 150 + [225] * 26
    assert Fraction(sum(hull), 225 * len(hull)) == Fraction(127, 264)
    assert 32 * histogram_bound(hull) == 3 * 30 * len(hull)
    return cases


def star_rows(pivot, sites, count, false, twin=False):
    rows = []
    for bank, equal in enumerate(BANKS[count]):
        for j, truth in enumerate(truth_pairs(equal, false, bank)):
            index = 30 * bank + 2 * j
            signed = [(-1 if bit ^ twin else 1) * v
                      for bit, v in zip(truth, sites[index:index + 2])]
            rows.append(((-1 if bank else 1) * pivot, *signed))
    return rows


def connected(rows):
    graph = nx.Graph()
    graph.add_edges_from((abs(p), abs(e)) for p, a, b in rows for e in (a, b))
    return nx.is_connected(graph)


def chain_fixture(counts):
    rows, guide, plant = [], {}, {}
    remaining = histogram_bound(counts)
    for idx, c in enumerate(counts):
        sites = [len(counts) + 60 * idx + j + 1 for j in range(60)]
        if idx:
            sites[0] = len(counts) + 60 * (idx - 1) + 59
        false = min(remaining, BANKS[c][0])
        remaining -= false
        rows.extend(star_rows(idx + 1, sites, c, false))
        plant[idx + 1] = 1
        for j, name in enumerate(sites):
            guide[name] = 0
            plant[name] = j % 2
    result = score_histogram(rows, guide)
    assert connected(rows)
    assert literal_score(rows, plant) == 0
    assert remaining == 0 and result.counts == dict(enumerate(counts, start=1))
    assert literal_score(rows, result.word) == result.loss == histogram_bound(counts)
    return result.loss


def balanced_fixture(degree, layers, high):
    assert degree % 4 == 0
    pivots = degree * layers
    rows, guide, plant = [], {}, {}
    for layer, index in product(range(layers), range(degree)):
        pivot = degree * layer + index + 1
        twin = index % 2
        count = (95 if index % 4 < 2 else 105) if high else 100
        sites = []
        for port in range(60):
            shift = int(index == 0 and port == 0)
            v = pivots + 60 * ((layer + shift) % layers) + port + 1
            sites.append(v)
            guide[v] = 0
            plant[v] = port % 2
        plant[pivot] = 1 - twin
        rows.extend(star_rows(pivot, sites, count, BANKS[count][0] // 2, twin))
    return rows, guide, plant


def raw_controls():
    result = []
    for degree, layers in product((4, 8), (1, 3, 5, 7)):
        scopes = common_plant = None
        pivots = degree * layers
        for high in (False, True):
            rows, guide, plant = balanced_fixture(degree, layers, high)
            unsigned = [tuple(map(abs, row)) for row in rows]
            assert connected(rows)
            if high:
                assert unsigned == scopes and plant == common_plant
            scopes, common_plant = unsigned, plant
            names = [tuple(map(abs, row)) for row in rows]
            if high:
                assert scopes == names and common_plant == plant
            scopes, common_plant = names, plant
            graph = nx.Graph()
            for p, a, b in names:
                graph.add_edges_from(((p, a), (p, b)))
            assert nx.is_connected(graph)
            degree_counts = Counter(s for _, a, b in rows for s in (a, b))
            assert all(degree_counts[v] == degree_counts[-v] == degree // 2 for v in guide)
            bins = Counter()
            for p in range(pivots):
                rr = rows[30 * p:30 * (p + 1)]
                flags = [[(a < 0, b < 0) for _, a, b in rr[i:i + 15]] for i in (0, 15)]
                bins[sum(x != y for x in requests(0, flags[0]) for y in requests(1, flags[1]))] += 1
            scored = score_histogram(rows, guide)
            assert bins == Counter(scored.counts.values())
            assert sum(c * mult for c, mult in bins.items()) == 100 * pivots
            expected = 3 * pivots if high else 5 * pivots // 2
            for bit in (0, 1):
                fixed = {v: bit for v in guide}
                assert literal_score(rows, optimal_word(rows, fixed)) == expected
            assert literal_score(rows, plant) == 0
            assert literal_score(rows, scored.word) == scored.loss == scored.upper_loss == expected
            result.append(expected)
    original_degree = 3571320
    assert 32 * (5 * original_degree // 2) < 90 * original_degree < 32 * 3 * original_degree
    return len(result), result


def native_controls():
    records = []
    for decorated in (False, True):
        common_scopes = None
        for high in (False, True):
            rows, guide, plant = balanced_fixture(4, 5, high)
            _, _, blocks = print_native(rows, decorated)
            flat = [r for block in blocks for r in block]
            received, gauge = transformed(flat, Random(43015))
            scopes = [tuple(map(abs, r)) for r in received]
            if high:
                assert scopes == common_scopes
            common_scopes = scopes
            scores = []
            for ext in (guide, {v: plant[v] for v in guide}):
                renamed = {abs(gauge[v]): bit ^ (gauge[v] < 0) for v, bit in ext.items()}
                out = printed_histogram_word(received, renamed)
                assert out.word.keys() == {v for row in scopes for v in row}
                assert literal_score(received, out.word) == out.loss
                scores.append(out.loss)
            assert scores == [60 if high else 50, 0]
            records.append((len(received), *scores))
    return records


def voltage_words():
    identity = (1, 0, 0, 1)

    def multiply(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h

    matrices = {}
    for i in (1, 2, 3):
        a, b, c, d = 1 + 4 * i, -8 * i * i, 2, 1 - 4 * i
        matrices[i], matrices[-i] = (a, b, c, d), (d, -b, -c, a)
        assert multiply(matrices[i], matrices[-i]) == identity
    norm = max(max(abs(a) + abs(b), abs(c) + abs(d)) for a, b, c, d in matrices.values())
    modulus = norm ** 5 + 2
    words = [(0, identity)]
    tested = 0
    for _ in range(5):
        words = [(j, multiply(m, value)) for i, m in words for j, value in matrices.items()
                 if i != -j]
        for _, m in words:
            assert any((a - b) % modulus for a, b in zip(m, identity))
        tested += len(words)
    return tested


if __name__ == "__main__":
    print("Bank splits, direct four-site comparisons and two-star optima", finite_prices())
    print("Corrupted report budgets and rational thresholds", corrupted_reports())
    print("Literal sharp scores on the minimum pair, equality and frontier controls",
          [chain_fixture(c) for c in ([100, 100], [95, 105], [100] * 15 + [225],
                                      [88] * 150 + [225] * 26, sorted(BANKS))])
    print("Balanced signed inputs and their optimized word losses", raw_controls())
    print("Microscopic rows, guided score and planted score on identical received scopes", native_controls())
    print("Nonidentity reduced voltage products", voltage_words())
