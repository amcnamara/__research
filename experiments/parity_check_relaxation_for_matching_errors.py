"""Marginals satisfying one or several signed checks on a residual set of error flags."""

from affine_product_side_search import bit_rank, solve_rows
from odd_bases_on_signed_source_clauses import odd_equation
from overlapping_matching_error_patches import PatchParity, indices


def span_words(basis):
    words = [0]
    for row in basis:
        words.extend([word ^ row for word in words])
    return words


def parity_interval(weights, unit):
    """Attainable odd-parity probabilities, in units of 1/unit, at supplied marginals."""
    if unit <= 0:
        raise ValueError("the common probability denominator must be positive")
    lo = hi = 0
    for weight in weights:
        if not 0 <= weight <= unit:
            raise ValueError("invalid bit marginal")
        lo, hi = (max(lo - weight, weight - hi, 0),
                  unit - max(lo - (unit - weight), unit - weight - hi, 0))
    return lo, hi


def accepts_check(row, right, weights, unit):
    if row < 0 or row.bit_length() > len(weights) or right not in (0, 1):
        raise ValueError("invalid parity specification")
    lo, hi = parity_interval((weights[j] for j in indices(row)), unit)
    return lo <= unit * right <= hi


def accepts_check_pair(first, second, right, weights, unit):
    """Price both checks jointly using the attainable parity of their shared coordinates."""
    if min(first, second) < 0 or (first | second).bit_length() > len(weights) or right not in range(4):
        raise ValueError("invalid two-check specification")
    groups = (first & ~second, second & ~first, first & second)
    intervals = []
    for mask, opposite in zip(groups, (right & 1, right >> 1, 0)):
        lo, hi = parity_interval((weights[j] for j in indices(mask)), unit)
        intervals.append((unit - hi, unit - lo) if opposite else (lo, hi))
    return max(lo for lo, _ in intervals) <= min(hi for _, hi in intervals)


def column_signature(rows, j):
    return sum(((row >> j) & 1) << i for i, row in enumerate(rows))


def disjoint_basis_groups(rows, free, group_count):
    """Find two disjoint full-rank column bases per group; retain every free column."""
    if group_count < 1 or len(bit_rank(rows)) != len(rows):
        raise ValueError("supply independent checks and a positive group count")
    if free < 0 or any(row < 0 for row in rows):
        raise ValueError("expected nonnegative binary masks")
    if group_count > free.bit_count():
        raise ValueError("insufficient free columns for nonempty groups")
    groups = [0] * group_count
    if rows:
        available = free
        for g in range(group_count):
            for _ in range(2):
                pivots = {}
                for j in indices(available):
                    col = column_signature(rows, j)
                    while col and col.bit_length() in pivots:
                        col ^= pivots[col.bit_length()]
                    if col:
                        pivots[col.bit_length()] = col
                        groups[g] |= 1 << j
                        available &= ~(1 << j)
                        if len(pivots) == len(rows):
                            break
                if len(pivots) != len(rows):
                    raise ValueError("could not pack the requested disjoint bases")
    else:
        available = free
    for i, j in enumerate(indices(available)):
        groups[i % group_count] |= 1 << j
    return tuple(groups)


def draw_within_group(rows, right, group, rng):
    """A uniform solution on the named group with zeros on all other coordinates."""
    locations = tuple(indices(group))
    local = [sum(((row >> j) & 1) << i for i, j in enumerate(locations)) for row in rows]
    system = [(mask, (right >> i) & 1) for i, mask in enumerate(local)]
    result = solve_rows(system, len(locations))
    if result is None:
        raise ValueError("the selected group cannot represent that syndrome")
    word, directions = result
    for direction in directions:
        if direction and rng.getrandbits(1):
            word ^= direction
    return sum(1 << locations[i] for i in indices(word))


def matching_colors(near, free):
    """Partition free rows into matchings using the row-intersection graph."""
    colors = []
    for i in indices(free):
        for j, mask in enumerate(colors):
            if not mask & near[i]:
                colors[j] |= 1 << i
                break
        else:
            colors.append(1 << i)
    return tuple(colors)


def decode_marked_leaves(signed):
    """Recognize the five-occurrence leaf contacts, complete the syndrome, and check every row."""
    right = [odd_equation(row)[1] for row in signed]
    instance = PatchParity(signed, right)
    stars = {v: mask for v, mask in instance.stars.items() if mask.bit_count() == 5}
    remaining = 0
    for star in stars.values():
        remaining |= star
    marked = groups = 0
    while remaining:
        component = front = remaining & -remaining
        while front:
            following = 0
            for i in indices(front):
                for v in instance.scopes[i]:
                    following |= stars.get(v, 0)
            front = following & ~component
            component |= front
        remaining &= ~component
        if component.bit_count() != 25:
            return (), None, groups
        consensus = instance.consensus(component)
        if consensus is None or consensus[0] != component:
            return (), None, groups
        marked |= consensus[1]
        groups += 1
    if any(instance.near[j] & marked for j in indices(marked)):
        return (), None, groups
    equations = [(row, bit ^ ((marked >> i) & 1)) for i, (row, bit) in
                 enumerate(zip(instance.rows, right))]
    solved = solve_rows(equations, len(instance.names))
    if solved is None:
        return (), None, groups
    origin, kernel = solved
    directions = [v for v in kernel if v]
    if len(directions) != 2:
        return (), None, groups
    words = [sum(1 << (instance.names[i] - 1) for i in indices(origin ^ shift))
             for shift in span_words(directions)]
    return tuple(words), marked, groups
