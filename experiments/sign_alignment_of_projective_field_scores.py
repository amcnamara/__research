"""Exact GF(2) boundary counts for a chain of four-clause incidence trees."""

from itertools import product


def cell_rows(flipped):
    return ((1, 2, 3), (1, 4, 5), (2, 6, 7), (-3 if flipped else 3, 8, 9))


def chain_transfer(flipped, left=4, right=6):
    """Count incoming-to-outgoing support transitions, including the left activity."""
    if left == right or not {left, right} <= set(range(1, 10)):
        raise ValueError("expected distinct ports between 1 and 9")
    rows = cell_rows(flipped)
    interior = [v for v in range(1, 10) if v not in (left, right)]
    # Pack the four fixed-port truth tables into four small binary integers.
    fibers = [[0, 0], [0, 0]]
    for word in range(1 << 9):
        if all(any((word >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in rows):
            index = sum((word >> (site-1) & 1) << j for j, site in enumerate(interior))
            fibers[word >> (left-1) & 1][word >> (right-1) & 1] |= 1 << index

    states = ((1, 0), (0, 1), (1, 1))
    state_index = {state: j for j, state in enumerate(states)}
    patterns = [[sum(1 << word for word in range(1 << len(interior)) if pair[word >> i & 1])
                 for pair in states] for i in range(len(interior))]
    counts = [[0]*3 for _ in states]
    for activities in product(range(3), repeat=len(interior)):
        allowed = (1 << (1 << len(interior)))-1
        for masks, activity in zip(patterns, activities):
            allowed &= masks[activity]
        matrix = [[(allowed & fiber).bit_count() % 2 for fiber in row] for row in fibers]
        for i, (a, b) in enumerate(states):
            for x, y in states:
                out = tuple((a*x*matrix[0][j]) ^ (b*y*matrix[1][j]) for j in (0, 1))
                if out in state_index:
                    counts[i][state_index[out]] += 1
    return tuple(tuple(row) for row in counts)
