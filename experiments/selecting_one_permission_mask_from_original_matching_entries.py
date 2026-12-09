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


def parked_row_mask(side, read_missing):
    """Keep complete neighbor lists for rows with several remaining choices.

    This selector works on every matchable graph. Its raw read count adapts
    to the actual number of rows with at least two missing cells.
    """
    if side < 1:
        raise ValueError("positive side required")
    columns = list(range(side))
    retained = 0
    for row in range(side):
        last = columns[-1]
        hits = [j for j in columns[:-1] if read_missing(row, j)]
        last_edge = 1 << (row * side + last)
        if row == side - 1:
            retained |= sum(1 << (row * side + j) for j in hits)
            return perfect_matching(side, retained) or perfect_matching(side, retained | last_edge)
        if not hits or read_missing(row, last):
            hits.append(last)
        retained |= sum(1 << (row * side + j) for j in hits)
        if len(hits) == 1:
            columns.remove(hits[0])
    raise AssertionError("last row must return")


def one_extra_named_mask(side, read_missing):
    """Name a matching assuming at most one extra cell and a perfect matching."""
    if side < 1:
        raise ValueError("positive side required")
    columns = list(range(side))
    result = 0
    for row in range(side):
        count = len(columns)
        if count == 1:
            return result | (1 << (row * side + columns[0]))
        if count == 2:
            a, b = columns
            if read_missing(row, a) and read_missing(row + 1, b):
                left, right = a, b
            else:
                left, right = b, a
            return result | (1 << (row * side + left)) | (1 << ((row + 1) * side + right))
        hits = []
        for j in columns:
            if j == columns[-1] and not hits:
                hits.append(j)
                break
            if read_missing(row, j):
                hits.append(j)
                if len(hits) == 2:
                    break
        if len(hits) == 1:
            columns.remove(hits[0])
            result |= 1 << (row * side + hits[0])
            continue

        # Only this row is doubled. The other rows permute the singleton
        # columns together with one merged category for its two choices.
        a, b = hits
        categories = [j for j in columns if j not in hits]
        merged = True
        for other in range(row + 1, side):
            if merged:
                chosen = next((j for j in categories if read_missing(other, j)), None)
                if chosen is None:
                    if read_missing(other, a):
                        chosen, parked = a, b
                    else:
                        chosen, parked = b, a
                    result |= 1 << (row * side + parked)
                    merged = False
                else:
                    categories.remove(chosen)
            else:
                chosen = next((j for j in categories[:-1] if read_missing(other, j)), categories[-1])
                categories.remove(chosen)
            result |= 1 << (other * side + chosen)
        return result
    raise AssertionError("the promise supplies a final matching")
