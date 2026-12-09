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


def build(n, doubles):
    if n < 2:
        raise ValueError("The original protected construction starts at side two")

    def acquire(file, host, board):
        return expose_conflicts(file, host, board, histogram_conflicts(board, doubles))

    return build_from_exposure(n, acquire)
