"""Check exact opposition costs and ordinary completions on balanced pivot stars."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import matching_sides, pair_clauses, printed_trial


def triangle_source(formula, rng):
    pivots = sorted({abs(v) for row in formula for v in row})
    fresh = max(pivots) + 1
    groups, witness = [], {}
    occurrences = Counter()
    for clause in formula:
        assert len(set(map(abs, clause))) == 3
        sites = list(range(fresh, fresh + 3))
        fresh += 3
        gauge = [rng.randrange(2) for _ in sites]
        group = []
        for i, p in enumerate(clause):
            j = (i + 1) % 3
            edge_flip = rng.randrange(2)
            a = -sites[i] if gauge[i] ^ edge_flip else sites[i]
            b = -sites[j] if gauge[j] ^ edge_flip else sites[j]
            group.append((p, a, b))
            occurrences[p] += 1
            witness[sites[i]] = int(a > 0)
        groups.append(group)
    for pivot in pivots:
        for p in (pivot, -pivot):
            if occurrences[p] > 15:
                raise ValueError("pivot sign exceeds fifteen occurrences")
            for _ in range(15 - occurrences[p]):
                a, b = (fresh if rng.randrange(2) else -fresh,
                        fresh + 1 if rng.randrange(2) else -(fresh + 1))
                groups.append([(p, a, b)])
                witness[fresh], witness[fresh + 1] = int(a > 0), 0
                fresh += 2
    return pivots, groups, witness


def group_histogram(group, pivot_word):
    names = sorted({abs(v) for row in group for v in row[1:]})
    hist = Counter()
    for bits in product((0, 1), repeat=len(names)):
        x = dict(zip(names, bits))
        errors = 0
        for p, a, b in group:
            active = pivot_word[abs(p)] == int(p < 0)
            equal = (x[abs(a)] ^ (a < 0)) == (x[abs(b)] ^ (b < 0))
            errors += active and equal
        hist[errors] += 1
    return hist


def multiply(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i+j] += a*b
    return result


def check_family(formula, rng):
    pivots, groups, witness = triangle_source(formula, rng)
    rows = [row for group in groups for row in group]
    assert all(count == 1 for count in Counter(tuple(sorted(pair))
               for row in rows for pair in combinations(map(abs, row), 2)).values())
    sides = matching_sides(rows, pivots)
    assert all(len(edges) == 15 for edges in sides.values())
    assert not pair_clauses(sides)
    n, m = len(witness), 15 * len(pivots)
    fibers = 0
    zero_fibers = 0
    checked_coefficients = 0
    for bits in product((0, 1), repeat=len(pivots)):
        pivot_word = dict(zip(pivots, bits))
        v = literal_score(formula, pivot_word)
        assert literal_score(rows, {**pivot_word, **witness}) == 0
        hist = Counter({0: 1})
        for group in groups:
            hist = multiply(hist, group_histogram(group, pivot_word))
        predicted = Counter({i: (1 << (n-m)) * comb(m-3*v, i) for i in range(m-3*v+1)})
        for _ in range(v):
            predicted = multiply(predicted, {1: 6, 3: 2})
        assert hist == predicted and sum(hist.values()) == 1 << n
        assert min(hist) == v and hist[v] == (1 << (n-m)) * 6**v
        fibers += 1
        zero_fibers += v == 0
        checked_coefficients += m+1
    lifted = 0
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed, names = transformed([row for block in blocks for row in block], rng)
        supplied = {abs(names[p]): rng.randrange(2) for p in pivots}
        word, score = printed_trial(printed, pivot_bits=supplied)
        assert score == 0 and literal_score(printed, word) == 0
        assert all(word[p] == bit for p, bit in supplied.items())
        lifted += len(printed)
    return fibers, zero_fibers, checked_coefficients, lifted


if __name__ == "__main__":
    corners = [tuple(i*s for i, s in enumerate(signs, 1))
               for signs in product((-1, 1), repeat=3)]
    rng = Random(830)
    for formula, expected in ((corners, 0), (corners[1:], 1),
                              (corners + [(1, -3, 4), (-1, 2, -4)], 0)):
        result = check_family(formula, rng)
        assert result[1] == expected
        print("pivot words, exactly feasible, histogram coefficients, physical clauses", *result)
