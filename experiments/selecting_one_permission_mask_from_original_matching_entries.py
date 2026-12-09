"""Choose one permutation-mask file using individual original cross switches."""

from private_compilation import augment_matching


def perfect_matching(side, allowed):
    """Return the cell mask of a perfect matching, or zero on a deficient graph."""
    neighbors = [[j for j in range(side) if allowed & (1 << (i * side + j))]
                 for i in range(side)]
    owner = augment_matching(neighbors, side)
    if -1 in owner:
        return 0
    return sum(1 << (i * side + j) for j, i in enumerate(owner))


def select_mask(side, read_missing):
    """On every matchable input return a matching using only the callback for access.

    On a deficient input the returned mask can be arbitrary. The proof verifier
    still checks the original clauses. Each queried cell is fresh.
    """
    if side < 1:
        raise ValueError("positive side required")
    lower = 0
    upper = (1 << (side * side)) - 1
    while True:
        candidate = perfect_matching(side, upper)
        if not candidate:
            return 0
        unknown = candidate & ~lower
        forced = 0
        while unknown:
            edge = unknown & -unknown
            if not perfect_matching(side, upper ^ edge):
                forced |= edge
            unknown ^= edge
        shared = perfect_matching(side, lower | forced)
        if shared:
            return shared
        choices = candidate & ~(lower | forced)
        edge = choices & -choices
        i, j = divmod(edge.bit_length() - 1, side)
        if read_missing(i, j):
            lower |= edge
        else:
            upper ^= edge


def ferrers_mask(side, read_missing):
    """The rows have known order; each column has an unknown last missing row."""
    remaining = list(range(side))
    result = 0
    for column in range(side):
        lo, hi = 0, len(remaining) - 1
        while lo < hi:
            middle = (lo + hi + 1) // 2
            if read_missing(remaining[middle], column):
                lo = middle
            else:
                hi = middle - 1
        row = remaining.pop(lo)
        result |= 1 << (row * side + column)
    return result


class NumberedSwitchReader:
    """Read the switch record at its public clause number in input DIMACS.

    The transport supplies line_at(zero_based_clause_number). Its indexing
    cost for a sequential text file is separate from named entry probes.
    """

    def __init__(self, host, side, line_at):
        self.host = host
        self.side = side
        self.line_at = line_at
        self.transcript = []

    def __call__(self, row, column):
        n = self.side
        if not (0 <= row < n and 0 <= column < n):
            raise ValueError("invalid original cross address")
        vertices = 2 * n + 2
        pair = row * (2 * vertices - row - 1) // 2 + n + column - row - 1
        clause_number = len(self.host.clauses) + 8 * pair + 7
        product, sign, b, zero = map(int, self.line_at(clause_number).split())
        a = len(self.host.fields) + 3 * pair + 1
        if (product, abs(sign), b, zero) != (-self.host.permissions[pair], a, a + 1, 0):
            raise ValueError("received record disagrees with the public numbering")
        missing = sign > 0
        self.transcript.append((row, column, clause_number, missing))
        return missing
