"""Assignment-local writers for the original missing matching entries."""

from collections.abc import Callable

Predicate = Callable[[int], bool]


def satisfies(clauses, assignment):
    return all(any(bool(assignment & (1 << (abs(lit) - 1))) == (lit > 0)
                   for lit in clause) for clause in clauses)


def split_rectangle(variables, row, col, predicate: Predicate):
    """Two address halves in an upper block; every diagonal entry is present."""
    low_bits = variables // 2
    upper_size = 1 << (variables - low_bits)
    lower_size = 1 << low_bits
    if row == col:
        return True
    if row < upper_size and upper_size <= col < upper_size + lower_size:
        return predicate((row << low_bits) | (col - upper_size))
    return False


def group_bounds(universe, groups, index):
    """Contiguous, disjoint groups with size at most ceil(universe / groups)."""
    return range(index * universe // groups, (index + 1) * universe // groups)


def grouped_entry(variables, side, row, col, predicate: Predicate, *, hub):
    """A true group exchanges its own diagonal with two off-diagonal entries."""
    if side < 3:
        raise ValueError("the cyclic and hub tests use side at least three")
    if hub:
        groups = side - 1
        if row == col == 0:
            return True
        if row == col:
            index = row - 1
        elif min(row, col) == 0:
            index = max(row, col) - 1
        else:
            return False
    else:
        groups = side
        if row == col or col == (row + 1) % side:
            index = row
        elif row == (col + 1) % side:
            index = col
        else:
            return False
    active = any(predicate(word) for word in group_bounds(1 << variables, groups, index))
    return not active if row == col else active


def board(side, entry):
    return sum(int(entry(i, j)) << (side * i + j)
               for i in range(side) for j in range(side))


def decode_rectangle(variables, side, omitted):
    """Read an assignment from the compact canonical answer; None denotes no cell."""
    if omitted is None or not 0 <= omitted < side * side:
        return None
    row, col = divmod(omitted, side)
    low_bits = variables // 2
    upper_size = 1 << (variables - low_bits)
    if row < upper_size and upper_size <= col < upper_size + (1 << low_bits):
        return (row << low_bits) | (col - upper_size)
    return None
