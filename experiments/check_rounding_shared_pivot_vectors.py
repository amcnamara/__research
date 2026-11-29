"""Full clone-index laws, sign-group prices, and complete word checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
from random import Random
from unittest.mock import patch

from check_pivots_from_received_row_parities import faces, labelled, make_star
from check_quantum_memory_in_the_folded_pivot_test import raw_rows, retained_pair
from mixed_nae_rounding_at_the_original_clause_cutoff import conditional_mixed_word
from rounding_shared_pivot_vectors import active_edges, fair_opposition_word, finish, round_pivot_vectors, signed_groups
from signed_population_classes_on_robust_row_inputs import loss


AXES = ((5, 0), (3, 4), (-3, 4), (0, -5), (-4, -3))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def bank(address):
    return tuple((address * (i + 3) + (address >> (i + 1)) + i*i) % len(AXES) for i in range(4))


def index_histograms(rows):
    reduced = Counter()
    for (_, a, b, phase), weight in rows.items():
        reduced[bank(a), bank(b), phase, a == b] += weight
    histograms = []
    for i, j in product(range(4), repeat=2):
        hist = Counter()
        for (a, b, phase, same), weight in reduced.items():
            c = (-1)**phase * dot(AXES[a[i]], AXES[b[i if same else j]])
            hist[c] += weight
        histograms.append(hist)
    return histograms


def priced_pair(left, right, inject):
    schedules = permutations(range(4)) if inject else product(range(4), repeat=4)
    parities = Counter()
    gram_min = 0
    mass = 0
    for i, j, k, l in schedules:
        for c, a in left[4*i+j].items():
            for d, b in right[4*k+l].items():
                weight = a*b
                for x, y in product((-1, 1), repeat=2):
                    parities[x, y] += weight*(25 + x*c)*(25 + y*d)
                gram_min += weight*min(25+c, 25+d)
                mass += weight
    probabilities = {key: F(v, 2500*mass) for key, v in parities.items()}
    assert sum(probabilities.values()) == 1
    gram_min = F(gram_min, 50*mass)
    return probabilities, gram_min


def tv(first, second):
    return sum(abs(first[k] - second[k]) for k in first) / 2


def complete_printer(counts):
    records = []
    fair = {key: F(1, 4) for key in product((-1, 1), repeat=2)}
    for u in range(3):
        sides = raw_rows(u)
        counts["literal signed row-pair types"] += sum(map(len, sides))
        for p in range(2):
            original = (sides[p], sides[3 ^ p])
            kept, mass = retained_pair(*original)
            if not mass:
                continue
            pre = tuple(index_histograms(side) for side in original)
            post = tuple(index_histograms(side) for side in kept)
            old, _ = priced_pair(*pre, False)
            independent, independent_min = priced_pair(*post, False)
            injected, injected_min = priced_pair(*post, True)
            assert independent[1, 1] <= independent_min
            assert injected[1, 1] < injected_min
            assert injected_min >= F(1, 4) - tv(injected, fair)
            assert tv(injected, independent) <= 1 - F(24, 4**4)
            counts["distinct-index schedules on retained old pivots"] += 24
            records.append((mass, injected, injected_min, old))
    total = sum(r[0] for r in records)
    reps = [((40*total + 2*r[0] - 1)//(2*r[0])) * (2*r[0])**2 for r in records]
    assert all(F(rep, sum(reps)) <= F(11, 10)*r[0]/total for rep, r in zip(reps, records))
    gram = sum(F(w, sum(reps))*r[2] for w, r in zip(reps, records))
    distance = sum(F(w, sum(reps))*tv(r[1], fair) for w, r in zip(reps, records))
    assert gram >= F(1, 4) - distance
    return gram, distance


def planar_check(counts):
    actual = faces()
    rng = Random(3059)
    graph = [actual[1, 0, f] for f in (1, 2)]
    a, b = next(iter(graph[0]))
    c = next(v for v in range(256) if (a, v) in graph[0] and (v, b) in graph[0])
    x, y = next(iter(graph[1]))
    chart = [((0, i, j, graph[0][i, j][0], t, u), (1, x, y, graph[1][x, y][0], v, w))
             for i, j in ((a, b), (b, c), (c, a)) for t, u, v, w in permutations(range(5), 4)]
    big = [make_star((15, 15), 60, graph, (), rng) for _ in range(8)]
    for stars in (chart, big):
        clauses, pivots = labelled(stars)
        clauses = [tuple(rng.sample(row, 3)) for row in rng.sample(clauses, len(clauses))]
        outside = {abs(v) for row in clauses for v in row} - set(pivots)
        fair_word, fair_cost, bound = fair_opposition_word(clauses, pivots)
        scalar = {v: (1-2*fair_word[v],) for v in outside}
        assert active_edges(signed_groups(clauses, set(pivots)), scalar)[1] == fair_cost <= bound
        counts["named clauses in deterministic fair-price controls"] += len(clauses)
        for _ in range(3):
            axes = {v: tuple(F(h, 5) for h in rng.choice(AXES)) for v in outside}
            word, actual_loss = round_pivot_vectors(clauses, pivots, axes)
            groups = signed_groups(clauses, set(pivots), axes)
            values = []
            for g in product(range(-5, 6), repeat=2):
                projections = {v: dot(g, vec) for v, vec in axes.items()}
                if all(projections.values()):
                    _, score = finish(groups, {v: int(h < 0) for v, h in projections.items()})
                    values.append(score)
            assert values and min(values) == actual_loss == loss(clauses, word)
            assert set(word) == outside | set(pivots)
            counts["genuine printed clauses rescored after one common planar cut"] += len(clauses)

    # Test exact antipodes in a rank-three representation at the public 15+15 cutoff.
    clauses, pivots = labelled([big[0]])
    outside = {abs(v) for row in clauses for v in row} - set(pivots)
    rows = [r for r in clauses if r[0] > 0]
    axes = {v: (F(0), F(3, 5), F(4, 5)) for v in outside}
    for j, (_, x, y) in enumerate(rows):
        a = tuple(int(i == j % 3) for i in range(3))
        axes[x] = a
        axes[abs(y)] = tuple((-1 if y > 0 else 1)*z for z in a)
    groups = signed_groups(clauses, set(pivots), axes)
    assert active_edges(groups, axes)[1] == 0
    answer, failed = round_pivot_vectors(clauses, pivots, axes)
    assert loss(clauses, answer) == failed == 0
    counts["original rows in the rank-three exact-antipode witness"] += len(clauses)


def finite_grid_path(counts):
    # The conditional-expectation engine receives a small exact product grid
    # here, allowing independent enumeration of every rounded pair. The
    # certified high-resolution quantile law is checked in its own suite.
    clauses = []
    axes = {}
    for i, (a, b, c, d) in enumerate(product((1, -1), repeat=4)):
        clauses.extend(((i+1, a*101, b*102), (-i-1, c*103, d*104)))
    axes.update({101: (1, 0, 0), 102: (0, 1, 0), 103: (0, 0, 1), 104: (0, 1, 0)})
    # Add a common pair of identical-sign rows per polarity so the coordinate
    # candidates miss the strict cutoff and the actual fallback is exercised.
    for j in range(1, 17):
        for polarity, first in ((j, 105), (-j, 109)):
            for x, y in ((first, first+1), (-first-2, -first-3)):
                clauses.append((polarity, x, y))
    for v in range(105, 113):
        axes[v] = (1, 0, 0)
    class TinyGrid:
        mesh = 3
        def __init__(self, required):
            assert required == 131072 * 4
        def quantile(self, j):
            return (-1, 0, 1)[j]
    with patch("rounding_shared_pivot_vectors.GaussianQuantiles", TinyGrid):
        with patch("rounding_shared_pivot_vectors.conditional_mixed_word", wraps=conditional_mixed_word) as used:
            word, failed = round_pivot_vectors(clauses, range(1, 17), axes)
            assert used.call_count == 1 and failed == loss(clauses, word)
    counts["finite-grid fallback clauses scored on the returned complete word"] += len(clauses)


def sharp_price(counts):
    for m in range(1, 33):
        numerator = sum(min(i, j)*comb(m, i)*comb(m, j) for i, j in product(range(m+1), repeat=2))
        assert F(numerator, m*4**m) == (1 - F(comb(2*m, m), 4**m)) / 2
        counts["balanced binomial prices"] += 1
    assert F(87856, 100000)*F(5, 7) - F(5, 8) > F(1, 400)
    assert F(1, 8192) + F(1, 4096) < F(1, 400)


def main():
    counts = Counter()
    gram, distance = complete_printer(counts)
    planar_check(counts)
    finite_grid_path(counts)
    sharp_price(counts)
    for name, count in counts.items():
        print(count, name)
    print(f"Finite 1+1 mean group minimum {float(gram):.9f}, full-word distance {float(distance):.9f}.")


if __name__ == "__main__":
    main()
