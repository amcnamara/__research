"""A fixed protected stock file from n and the number of double rows."""

from itertools import combinations, product

from recovering_known_row_degrees_in_a_protected_matching_file import (
    build_from_exposure, expose_conflicts,
)


def histogram_conflicts(board, doubles):
    n = len(board)
    if type(doubles) != int or not 0 <= doubles <= n:
        raise ValueError("Expected the number of double rows in 0..n")
    # With h=0 the pair conflicts already imply all row triples.
    if doubles:
        for row in board:
            yield from combinations(row, 3)
    if doubles < n:
        pairs = [tuple(combinations(row, 2)) for row in board]
        for selection in combinations(range(n), doubles + 1):
            for choices in product(*(pairs[i] for i in selection)):
                yield tuple(cell for pair in choices for cell in pair)


def build_for_groups(n, groups):
    if n < 2:
        raise ValueError("The original protected construction starts at side two")
    groups = tuple((tuple(rows), h) for rows, h in groups)
    indices = [i for group, _ in groups for i in group]
    if (any(type(i) != int for i in indices) or sorted(indices) != list(range(n))
            or any(not rows or type(h) != int or not 0 <= h <= len(rows) for rows, h in groups)):
        raise ValueError("Expected a partition of the named rows and a legal count for each part")

    def conflicts(board):
        for rows, h in groups:
            yield from histogram_conflicts([board[i] for i in rows], h)

    def acquire(file, host, board):
        return expose_conflicts(file, host, board, conflicts(board))

    return build_from_exposure(n, acquire)


def build(n, doubles):
    return build_for_groups(n, ((range(n), doubles),))
