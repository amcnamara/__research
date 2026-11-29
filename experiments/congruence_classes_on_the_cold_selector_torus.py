"""Flat changes of the residue cross and exact whole-cycle zero-work counts."""

from itertools import product

from visible_residue_selector_patterns import CROSS, label


def origin_class(side, modulus):
    if side % modulus or modulus % 3:
        raise ValueError("use a divisor of the side that is a multiple of three")
    return {(r, c) for r, c in product(range(0, side, modulus), repeat=2)}


def pin_clause(side, modulus, row, column, changed=True):
    def bit(r):
        extra = changed and r % modulus == column % modulus == 0
        return int(label(CROSS, (r, column)) or extra)
    return bit(row), bit(row+side//2)


def _identity():
    return [[int(i == j) for j in range(4)] for i in range(4)]


def _multiply(left, right):
    return [[sum(left[i][k]*right[k][j] for k in range(4)) for j in range(4)]
            for i in range(4)]


def _compose(left, right):
    counts = _multiply(left[0], right[0])
    first = _multiply(left[0], right[1])
    second = _multiply(left[1], right[0])
    return counts, [[a+b for a, b in zip(x, y)] for x, y in zip(first, second)]


def _power(block, times):
    value = _identity(), [[0]*4 for _ in range(4)]
    while times:
        if times & 1:
            value = _compose(value, block)
        times //= 2
        if times:
            block = _compose(block, block)
    return value


def whole_cycle(side, modulus, changed=True, force_native=False):
    """Count zero-work raw words and their total original false clauses on the cyclic source."""
    if modulus % 12 or side % modulus or side <= 0:
        raise ValueError("expected a positive multiple of a twelve-divisible modulus")
    row_blocks = []
    for r in range(modulus):
        block = _identity(), [[0]*4 for _ in range(4)]
        for c in range(modulus):
            pin, clause = pin_clause(side, modulus, r, c, changed)
            matrix = [[0]*4 for _ in range(4)]
            marked = [[0]*4 for _ in range(4)]
            for a, b, d in product(range(2), repeat=3):
                failed = int(not (a or b or d))
                if a <= pin and not ((clause or force_native) and failed):
                    matrix[2*a+b][2*b+d] = 1
                    marked[2*a+b][2*b+d] = failed
            block = _compose(block, (matrix, marked))
        row_blocks.append(_power(block, side//modulus))
    period = _identity(), [[0]*4 for _ in range(4)]
    for block in row_blocks:
        period = _compose(period, block)
    full, leftover = divmod(side//2, modulus)
    whole = _power(period, full)
    for block in row_blocks[:leftover]:
        whole = _compose(whole, block)
    return tuple(sum(table[i][i] for i in range(4)) for table in whole)
