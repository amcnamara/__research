"""Exact source losses and optimal variable orders for specified signed words."""

from itertools import combinations

from conditional_implication_moments import solve_gf2
from two_literal_priorities_on_ordinary_covers import occurrences


ORBIT_TYPES = {
    13: "2112312020303200030211",
    17: "1132202100022310032303012230201100202130",
}


def cyclic_source(n):
    """Print each unordered triple once, preserving the cyclic port order of its orbit."""
    types = iter(map(int, ORBIT_TYPES[n]))
    seen = set()
    rows = []
    for j, k in combinations(range(1, n), 2):
        if (0, j, k) in seen:
            continue
        owner = next(types)
        for i in range(n):
            scope = (i, (i + j) % n, (i + k) % n)
            key = tuple(sorted(scope))
            assert key not in seen
            seen.add(key)
            rows.append(tuple(-(v + 1) if port == owner or owner == 3 else v + 1
                              for port, v in enumerate(scope)))
    assert next(types, None) is None
    return tuple(rows)


def accumulate_subsets(values):
    """Replace each entry by the sum over submasks of its address."""
    stride = 1
    while stride < len(values):
        for start in range(stride, len(values), 2 * stride):
            for i in range(start, start + stride):
                values[i] += values[i - stride]
        stride *= 2


def source_losses(rows):
    """Tabulate all source scores by expanding each forbidden-corner indicator."""
    names = sorted(occurrences(rows))
    bit = {v: 1 << i for i, v in enumerate(names)}
    coefficients = [0] * (1 << len(names))
    for row in rows:
        negative = sum(bit[-v] for v in row if v < 0)
        positive = sum(bit[v] for v in row if v > 0)
        subset = positive
        while True:
            coefficients[negative | subset] += (-1) ** subset.bit_count()
            if not subset:
                break
            subset = (subset - 1) & positive
    accumulate_subsets(coefficients)
    return coefficients


def best_order_for_word(rows, word):
    """Return the exact minimum binary loss and an attaining priority for a given word."""
    names = sorted(occurrences(rows))
    if word.keys() != set(names) or any(x not in (0, 1) for x in word.values()):
        raise ValueError("expected one Boolean value for every variable")
    index = {v: i for i, v in enumerate(names)}
    size = 1 << len(names)
    costs = [[0] * size for _ in names]
    raw = 0
    for row in rows:
        true = [abs(v) for v in row if word[abs(v)] == (v > 0)]
        if not true:
            raw += 1
        elif len(true) == 1:
            owner, = true
            peers = sum(1 << index[abs(v)] for v in row if abs(v) != owner)
            costs[index[owner]][peers] += 1
    for table in costs:
        accumulate_subsets(table)
    optimum = [0] * size
    first = [0] * size
    for remaining in range(1, size):
        choices = remaining
        best = len(rows) + 1
        while choices:
            low_bit = choices & -choices
            v = low_bit.bit_length() - 1
            candidate = costs[v][remaining] + optimum[remaining ^ low_bit]
            if candidate < best:
                best, first[remaining] = candidate, v
            choices ^= low_bit
        optimum[remaining] = best
    order = []
    remaining = size - 1
    while remaining:
        v = first[remaining]
        order.append(names[v])
        remaining ^= 1 << v
    return raw + optimum[-1], tuple(order)


def odd_truth_witness(rows):
    """Solve for an odd number of true literals in every row, when consistent."""
    names = sorted(occurrences(rows))
    index = {v: i for i, v in enumerate(names)}
    equations = [(sum(1 << index[abs(v)] for v in row), 1 ^ (sum(v < 0 for v in row) % 2))
                 for row in rows]
    mask = solve_gf2(equations)
    if mask is None:
        return None
    return {v: (mask >> i) & 1 for i, v in enumerate(names)}


def stitch_copies(rows, copies):
    """Transfer the last port of the last row to the next block around a cycle."""
    names = sorted(occurrences(rows))
    if copies < 1:
        raise ValueError("expected at least one copy")
    index = {v: j + 1 for j, v in enumerate(names)}
    stitched = []
    for block in range(copies):
        for j, row in enumerate(rows):
            lifted = []
            for port, lit in enumerate(row):
                dest = (block + 1) % copies if (j, port) == (len(rows) - 1, 2) else block
                site = dest * len(names) + index[abs(lit)]
                lifted.append(site if lit > 0 else -site)
            stitched.append(tuple(lifted))
    return tuple(stitched)
