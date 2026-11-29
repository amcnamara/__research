"""Recognize positive success of the square-code relinearization over a prime field."""

from full_support_on_regular_column_directions import echelon, products
from selecting_nonseparating_matchings import common_basis


def restricted_rank(rows, sites, prime):
    sites = sorted(sites)
    return len(echelon(([row[i] for i in sites] for row in rows), len(sites), prime)[1])


def rank_test(linear, square, differences, sites, prime):
    weighted = [[a*b % prime for a,b in zip(row,differences)] for row in linear]
    return restricted_rank(square+weighted, sites, prime) == len(linear)+len(square)


def disjoint_certificate(columns, dimension, prime):
    """Return disjoint bases and an allowed difference vector, or None."""
    assert prime > 2
    ground = set(range(len(columns)))
    linear = [list(row) for row in zip(*columns)] if columns else [[] for _ in range(dimension)]
    assert len(linear) == dimension and restricted_rank(linear,ground,prime) == dimension
    square = products(columns,dimension,2,prime)
    selected = common_basis(ground,
        lambda s: restricted_rank(linear,s,prime) == len(s),
        lambda s: restricted_rank(square,ground-s,prime) == len(square))
    if len(selected) != dimension:
        return None
    candidates = sorted(ground-selected)
    restricted = [[row[i] for i in candidates] for row in square]
    pivots = echelon(restricted,len(candidates),prime)[1]
    other = {candidates[j] for j in pivots}
    sites = selected | other
    difference = [int(i not in other) for i in range(len(columns))]
    assert rank_test(linear,square,difference,sites,prime)
    for j in sorted(other):
        difference[j] = 1
        if not rank_test(linear,square,difference,sites,prime):
            difference[j] = 2
            assert rank_test(linear,square,difference,sites,prime)
    return sorted(selected), sorted(other), tuple(difference)
