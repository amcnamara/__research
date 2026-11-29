"""Literal permutation, parity-distance and perturbation checks on one clone table."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

from high_girth_tables_for_balanced_pivot_sources import (
    excludes_short_row_dependencies, find_palette, lift_table, ordinary_rows, sample_table,
)


def pivot_even_masks(half_degree, pivots):
    masks = [x for x in range(1 << half_degree) if x.bit_count() % 2 == 0]
    for choice in product(masks, repeat=pivots):
        yield sum(x << (i*half_degree) for i, x in enumerate(choice))


def literal_cycle_weights(tuples, alphabet, rows_per_pivot):
    source = [tuple(i if i % 3 else -i for i in range(1, 2*rows_per_pivot+1))]
    rows = ordinary_rows(lift_table(source, [tuples], alphabet))
    # Label every received column directly and test every even choice at the pivot.
    vectors = [sum(1 << abs(v) for v in row) for row in rows]
    weights = {}
    for subset in pivot_even_masks(rows_per_pivot, len(tuples)):
        value = 0
        for i, column in enumerate(vectors):
            if subset & (1 << i):
                value ^= column
        if not value:
            weights[subset] = subset.bit_count()
    return weights


def slot_counts(subset, n, rows_per_pivot, row_type):
    return tuple(sum((subset >> (rows_per_pivot*(layer*n+j) + row_type)) & 1
                     for j in range(n)) for layer in (0,1))


def probability_on_two_layers(subset, n, rows_per_pivot):
    # Each row has two independent labelled slots. At a slot the chosen sets
    # in the two independent permutations have to coincide.
    probability = F(1)
    for row_type in range(rows_per_pivot):
        left, right = slot_counts(subset, n, rows_per_pivot, row_type)
        if left != right:
            return F(0)
        probability /= comb(n, left)**2
    return probability


def two_layer_suite(n, rows_per_pivot, all_labels):
    orders = tuple(permutations(range(n)))
    slots = 2*rows_per_pivot
    first_layers = product(orders, repeat=slots) if all_labels else [(orders[0],)*slots]
    frequencies = Counter()
    counts = 0
    thresholds = 0
    for first in first_layers:
        for second in product(orders, repeat=slots):
            tuples = sample_table([[first, second]])[0]
            cycles = literal_cycle_weights(tuples, n, rows_per_pivot)
            frequencies.update(cycles.keys())
            minimum = min((weight for weight in cycles.values() if weight),
                          default=2*n*rows_per_pivot+1)
            for limit in (0, 1, 2, 3, 4, minimum-1, minimum):
                expected = limit < minimum or minimum > 2*n*rows_per_pivot
                assert excludes_short_row_dependencies(tuples,n,limit) == expected
                thresholds += 1
            counts += 1
    checked_masks = 0
    for subset in pivot_even_masks(rows_per_pivot, 2*n):
        prob = probability_on_two_layers(subset, n, rows_per_pivot)
        assert F(frequencies[subset],counts) == prob
        size = subset.bit_count()
        if 0 < size <= n:
            assert prob <= F(size, n-size+1)**size
        checked_masks += 1
    return counts, checked_masks, thresholds


def descent_and_search():
    size = 4
    layer = tuple(tuple((i+j) % size for i in range(size)) for j in range(4))
    repeated = sample_table([[layer,layer]])[0]
    assert all(len(set(t)) == 4 for t in repeated)
    assert excludes_short_row_dependencies(repeated,size,3)
    assert not excludes_short_row_dependencies(repeated,size,4)
    controls = 0
    for take in range(1, len(repeated)+1):
        for indices in combinations(range(len(repeated)),take):
            retained = [repeated[i] for i in indices]
            # A dependency exists exactly when both copies of one tuple survive.
            doubled = len(set(retained)) < len(retained)
            assert excludes_short_row_dependencies(retained,size,4) != doubled
            controls += 1
    args = (2,2,1,2,0,4,F(1))
    original = find_palette(*args)
    certified = find_palette(*args, max_dependency_weight=4)
    assert original == certified
    assert certified is not None
    # With one row per private pivot all rows are independent.
    assert excludes_short_row_dependencies(certified[0],2,4)
    balanced = find_palette(4,4,1,1,0,4,F(1),max_dependency_weight=6)
    assert balanced is not None and len(balanced[0]) == 4
    assert min((weight for weight in literal_cycle_weights(balanced[0],4,2).values()
                if weight), default=9) > 6
    return controls


def rank_packing():
    # The regular reference has m parallel pairs. Each check added to a pair
    # gives the corresponding signed-cycle syndrome in the Hamming matrix.
    tested = 0
    for bits in (2,3,4):
        m = (1 << bits)-1
        minimum = 2*m + 1
        for choice in range(1,1 << m):
            syndrome = 0
            for j in range(m):
                if choice & (1 << j):
                    syndrome ^= j+1
            if not syndrome:
                minimum = min(minimum, 2*choice.bit_count())
            tested += 1
        assert minimum == 6
        radius = (minimum-1)//4
        assert sum(comb(m,j) for j in range(radius+1)) == 1 << bits
    return tested


def main():
    suites = [two_layer_suite(2,2,True), two_layer_suite(2,3,False),
              two_layer_suite(3,2,False)]
    tables, masks, distances = map(sum, zip(*suites))
    trims = descent_and_search()
    sums = rank_packing()
    print(f"{tables:,} labelled or symmetry-reduced palettes, {masks:,} exact mask "
          f"probabilities, {distances:,} literal distance checks")
    print(f"{trims} trimmed tables and both search entry points, {sums:,} "
          f"cycle sums for three tight perturbation budgets")


if __name__ == "__main__":
    main()
