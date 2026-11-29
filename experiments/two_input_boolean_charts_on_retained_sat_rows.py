"""Recover the affine feature constraints and the graph left by two-input truth tables."""

from functools import reduce
from operator import xor

from overlapping_matching_error_patches import dependencies, indices


def polynomial_rows(gates):
    """Return (rows, constant word, number of singleton columns, quadratic pairs).

    A gate (a, b, table) reads bit 2*x[a]+x[b] of its four-bit table.
    Repeated arguments use the diagonal. Only occurring mixed terms get columns.
    """
    gates = tuple(gates)
    if any(min(a, b, table) < 0 or table > 15 for a, b, table in gates):
        raise ValueError("expected two nonnegative site indices and a four-bit truth table")
    sites = max((max(a, b) + 1 for a, b, _ in gates), default=0)
    pair_index = {}
    rows = []
    offset = 0
    for j, (a, b, table) in enumerate(gates):
        z, y, x, xy = (table >> i & 1 for i in range(4))
        offset |= z << j
        if a == b:
            rows.append((z ^ xy) << a)
            continue
        row = ((z ^ x) << a) ^ ((z ^ y) << b)
        if z ^ y ^ x ^ xy:
            pair = tuple(sorted((a, b)))
            position = pair_index.setdefault(pair, sites + len(pair_index))
            row |= 1 << position
        rows.append(row)
    return tuple(rows), offset, sites, tuple(pair_index)


def graphic_reduction(rows, sites):
    """Drop the private mixed representatives and record how each graph edge lifts."""
    representatives = {}
    edges, lifts = [], []
    for index, row in enumerate(rows):
        mixed = row >> sites
        lift = 1 << index
        if mixed:
            if mixed.bit_count() != 1:
                raise ValueError("a row must have at most one quadratic coefficient")
            if mixed not in representatives:
                representatives[mixed] = index
                continue
            prior = representatives[mixed]
            row ^= rows[prior]
            lift |= 1 << prior
        if row.bit_count() > 2:
            raise ValueError("rows with the same mixed term must use its own endpoints")
        edges.append(row)
        lifts.append(lift)
    return tuple(edges), tuple(lifts)


def linear_combination(rows, selection):
    return reduce(xor, (rows[i] for i in indices(selection)), 0)


def directional_cost(true_rows, gates):
    """Return the two directional defects and the surviving graph after puncturing."""
    formal, _, sites, _ = polynomial_rows(gates)
    if len(true_rows) != len(formal):
        raise ValueError("the target and the chart must use the same row indices")
    candidate_checks = dependencies(formal)
    images = [linear_combination(true_rows, check) for check in candidate_checks]
    pivots = {}
    for v in images:
        while v:
            pos = v.bit_length()-1
            if pos not in pivots:
                pivots[pos] = v
                break
            v ^= pivots[pos]
    p = len(pivots)
    q = len(dependencies(true_rows)) - (len(candidate_checks)-p)
    selected = sum(1 << pos for pos in pivots)
    keep = tuple(i for i, row in enumerate(true_rows) if not row & selected)
    edges, lifts = graphic_reduction(tuple(formal[i] for i in keep), sites)
    return p, q, selected, keep, edges, lifts


def surviving_monomials(linear, pairs):
    """Find isolated singleton terms and an induced matching in a quadratic character."""
    adjacency = {}
    edges = {tuple(sorted(pair)) for pair in pairs}
    for a, b in edges:
        if a == b:
            raise ValueError("quadratic monomials must have distinct endpoints")
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)
    isolated = set(linear) - adjacency.keys()
    unavailable = set()
    matching = []
    for a, b in sorted(edges):
        if a in unavailable or b in unavailable:
            continue
        matching.append((a, b))
        unavailable.update((a, b))
        unavailable.update(adjacency[a])
        unavailable.update(adjacency[b])
    return tuple(sorted(isolated)), tuple(matching)
