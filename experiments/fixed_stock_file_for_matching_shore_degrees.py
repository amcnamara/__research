"""A fixed forward DRAT refutation from two-shore degree thresholds."""

from one_permissive_pivot_file_for_minimal_missing_matchings import (
    body_prefix, original_selection_count,
)


def degree_tests(side, missing):
    rows = [((missing >> (side*i)) & ((1 << side)-1)).bit_count() for i in range(side)]
    cols = [sum((missing >> (side*i+j)) & 1 for i in range(side)) for j in range(side)]
    return tuple((sum(d >= side-r+1 for d in rows) >= r,
                  sum(d >= r for d in cols) >= side-r+1)
                 for r in range(1, side+1))


def sort_shore(file, counts, start, size):
    """Keep the original lower count while sorting this shore, and record its gates."""
    trace = []
    for end in range(1, size):
        for j in reversed(range(end)):
            k = start+j
            a, b = counts.values[k:k+2]
            high, low = file.either(a, b), file.both(a, b)
            counts.change(k, high, low)
            if j+2 <= end:
                file.add(-counts.values[k+2], low)
            if j == 0:
                file.add(-low, high)
            trace.append((j, high, low))
    return trace


def conditional_sort(file, selected, products, source_trace):
    """On a selected vertex, its source-shore sorted bits imply the product sorter."""
    values = list(products)
    for j, source_high, source_low in source_trace:
        a, b = values[j:j+2]
        high, low = file.either(a, b), file.both(a, b)
        file.add(-selected, -source_high, high)
        file.add(-selected, -source_low, low)
        values[j:j+2] = high, low


def build(side):
    if side < 2:
        raise ValueError("expected at least two vertices per shore")
    host, file, vertices, links, comparators, success = body_prefix(side)
    common = len(file.ops)
    # The seven original pad rows imply these five short RUP clauses. Both
    # switch spellings stay exactly as the received CNF supplies them.
    for j in range(len(host.permissions)):
        a = len(host.fields)+3*j+1
        b = a+1
        for row in ((-a, -b), (-a, b), (-a,), (a, -b), (-b,)):
            file.add(*row)
    counts = original_selection_count(file, vertices, comparators, success, side+1)
    left_sort = sort_shore(file, counts, 0, side)
    right_sort = sort_shore(file, counts, side, side)
    left = counts.values[:side]
    right = counts.values[side:2*side]
    board = [[links[i, side+j] for j in range(side)] for i in range(side)]
    for i, row in enumerate(board):
        conditional_sort(file, vertices[i], row, right_sort)
    for j, col in enumerate(zip(*board)):
        conditional_sort(file, vertices[side+j], col, left_sort)

    for r in range(1, side+1):
        file.add(-left[side-r], -right[r-1])
    # A mux with both data inputs false is false even with an unknown
    # selector. These RUP consensus clauses make that fact unit-propagate.
    for i in range(1, len(counts.count)):
        old, new = counts.count[i-1:i+1]
        for h in range(1, counts.h+1):
            file.add(-new[h], old[h-1], old[h])
    for threshold in right:
        file.add(threshold)
    file.add()
    return host, file, common
