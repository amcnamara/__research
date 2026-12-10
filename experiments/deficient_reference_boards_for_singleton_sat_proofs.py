"""Signed sparse targets and local certificates outside the one-extra domain."""

from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges
from locally_writing_matching_masks_from_sat_assignment_tests import group_bounds


def exclusion(side, z):
    """Return fixed signed coordinates that exclude permutations and one extra."""
    double = []
    for transpose in (False, True):
        pairs = []
        for i in range(side):
            line = tuple(side * j + i if transpose else side * i + j for j in range(side))
            present = [k for k in line if z >> k & 1]
            if not present:
                return sum(1 << k for k in line)
            if len(present) >= 3:
                return sum(1 << k for k in present[:3])
            if len(present) == 2:
                pairs.append((i, present))
        if len(pairs) >= 2:
            return sum(1 << k for _, marked in pairs[:2] for k in marked)
        double.append(pairs)
    if not double[0]:
        return None
    (i, row), = double[0]
    (j, column), = double[1]
    if z >> (side * i + j) & 1:
        return None
    return sum(1 << k for k in row + column)


def spokes(side, locations, row, col, test, *, exact_extra=False):
    if exact_extra and side == 2:
        if row == 0:
            return True
        return any(test(w) for w in group_bounds(locations, 2, col))
    last = side - 1
    if exact_extra and (row, col) == (0, 1):
        return any(test(w) for w in group_bounds(locations, side, last))
    if row == col and row != last:
        return True
    if row != last and col != last:
        return False
    group = min(row, col)
    return any(test(w) for w in group_bounds(locations, side, group))


def spoke_mask(side, read):
    """On every source weight select one stock proof directly from a signed row."""
    last = side - 1
    order = list(range(side))
    if read(last, last):
        return permutation_edges(order)
    for i in range(last):
        if read(last, i) and read(i, last):
            order[i], order[last] = last, i
            return permutation_edges(order)
    return permutation_edges(order)


# Each of four bridges can be added by removing a different incident star edge.
# The old row 0 and column 0 have no common edge.
SWITCHES = (((1, 1), (1, 0)), ((1, 2), (0, 2)),
            ((2, 2), (2, 0)), ((2, 1), (0, 1)))


def four_bridges(locations, row, col, test):
    for group, (added, removed) in enumerate(SWITCHES):
        if (row, col) in (added, removed):
            active = any(test(w) for w in group_bounds(locations, 4, group))
            return active if (row, col) == added else not active
    return False
