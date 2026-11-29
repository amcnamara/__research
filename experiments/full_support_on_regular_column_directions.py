"""Construct and check full-support syndrome words from an explicit prime-field matrix."""

from collections import defaultdict
from itertools import combinations_with_replacement
from math import prod


def echelon(rows, width, prime):
    """Reduce the first width positions. Carry any extra right-hand sides along."""
    rows = [[value % prime for value in row] for row in rows]
    pivots = []
    for column in range(width):
        pos = len(pivots)
        index = next((i for i in range(pos, len(rows)) if rows[i][column]), None)
        if index is None:
            continue
        rows[pos], rows[index] = rows[index], rows[pos]
        scale = pow(rows[pos][column], -1, prime)
        rows[pos] = [value * scale % prime for value in rows[pos]]
        for i, row in enumerate(rows):
            if i != pos and row[column]:
                factor = row[column]
                rows[i] = [(a - factor*b) % prime for a, b in zip(row, rows[pos])]
        pivots.append(column)
    return rows, pivots


def direction_classes(columns, prime):
    groups = defaultdict(list)
    for i, column in enumerate(columns):
        scale = next((v % prime for v in column if v % prime), 0)
        if scale:
            inverse = pow(scale, -1, prime)
            direction = tuple(v * inverse % prime for v in column)
            groups[direction].append((i, scale))
    return groups


def syndrome(columns, word, dimension, prime):
    return tuple(sum(column[j] * value for column, value in zip(columns, word)) % prime
                 for j in range(dimension))


def products(columns, dimension, degree, prime):
    rows = ([prod(v[i] for i in indices) % prime for v in columns]
            for indices in combinations_with_replacement(range(dimension), degree))
    reduced, pivots = echelon(rows, len(columns), prime)
    return reduced[:len(pivots)]


def construct(columns, target, forbidden, prime):
    """Return an allowed word, or None if the syndrome is impossible.

    The dynamic program stores at most p**h states per layer, where h is the
    codimension of the repeated directions inside the span of all columns.
    """
    dimension = len(target)
    assert prime > 2 and len(forbidden) == len(columns)
    assert all(len(v) == dimension for v in columns)
    offset = syndrome(columns, forbidden, dimension, prime)
    target = tuple((a-b) % prime for a, b in zip(target, offset))
    groups = direction_classes(columns, prime)
    repeated = [v for v, items in groups.items() if len(items) >= 2]
    singles = [v for v, items in groups.items() if len(items) == 1]
    basis, pivots = echelon(repeated, dimension, prime)
    free = [i for i in range(dimension) if i not in pivots]

    def project(vector):
        vector = list(vector)
        for row, pivot in zip(basis, pivots):
            scale = vector[pivot]
            vector = [(a-scale*b) % prime for a, b in zip(vector, row)]
        return tuple(vector[i] for i in free)

    zero = (0,) * len(free)
    layer = {zero: None}
    trace = []
    for v in singles:
        direction = project(v)
        next_layer = {}
        options = range(1, prime) if any(direction) else (1,)
        for state in layer:
            for value in options:
                result = tuple((a+value*b) % prime for a, b in zip(state, direction))
                next_layer.setdefault(result, (state, value))
        trace.append(next_layer)
        layer = next_layer
    state = project(target)
    if state not in layer:
        return None
    # The dictionary values are sums of scaled, translated physical letters.
    totals = {}
    for v, layer in zip(reversed(singles), reversed(trace)):
        state, totals[v] = layer[state]
    residual = [(target[i] - sum(v[i]*totals[v] for v in singles)) % prime
                for i in range(dimension)]
    equations = [[v[i] for v in repeated] + [value] for i, value in enumerate(residual)]
    rows, pivot_groups = echelon(equations, len(repeated), prime)
    assert not any(row[-1] for row in rows[len(pivot_groups):])
    totals.update(dict.fromkeys(repeated, 0))
    for row, j in zip(rows, pivot_groups):
        totals[repeated[j]] = row[-1]

    word = [1] * len(columns)  # Loops also receive an allowed letter.
    for v, items in groups.items():
        total = totals[v]
        if len(items) == 1:
            summands = [total]
        else:
            tail = (total - (len(items)-2)) % prime
            first = 2 if tail == 1 else 1
            summands = [1] * (len(items)-2) + [first, (tail-first) % prime]
        for (index, scale), value in zip(items, summands):
            word[index] = value * pow(scale, -1, prime) % prime
    assert all(word) and syndrome(columns, word, dimension, prime) == target
    return tuple((y+b) % prime for y, b in zip(word, forbidden))
