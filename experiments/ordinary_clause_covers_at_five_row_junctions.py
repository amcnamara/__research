"""Connected cyclic covers of an ordinary signed, three-part source."""

from collections import defaultdict


def ordinary_cover(order, sheets, planted):
    """Rows are grouped by base clause. Names within each fiber are consecutive."""
    if order < 1 or order & (order - 1) or sheets < 1:
        raise ValueError("positive power-of-two order and positive sheet count required")
    if planted and sheets % 2:
        raise ValueError("the alternating witness requires an even number of sheets")
    rows = []
    for left in range(2 * order):
        i, alpha = divmod(left, 2)
        for right in range(2 * order):
            j, beta = divmod(right, 2)
            inner = (i & j).bit_count() % 2
            for gamma in range(2):
                signs = beta, gamma, alpha ^ inner
                names = left, 2 * order + right, 4 * order + gamma
                mid_shift = (1 ^ beta ^ gamma) if planted else 0
                end_shift = int(not planted and left == right == gamma == 0)
                offsets = 0, mid_shift, end_shift
                for sheet in range(sheets):
                    row = tuple(1 + name * sheets + (sheet + offset) % sheets
                                for name, offset in zip(names, offsets))
                    rows.append(tuple(-v if neg else v for v, neg in zip(row, signs)))
    return rows


def walk_return(rows, sheets, steps):
    """Follow a closed sequence of (base clause, incoming port, outgoing port)."""
    current = list(range(sheets))
    start = previous = None
    for clause, incoming, outgoing in steps:
        maps = {}
        for row in rows[clause * sheets:(clause + 1) * sheets]:
            old_base, old = divmod(abs(row[incoming]) - 1, sheets)
            new_base, new = divmod(abs(row[outgoing]) - 1, sheets)
            maps[old] = new
        if previous is not None and previous != old_base:
            raise ValueError("nonincident walk steps")
        if start is None:
            start = old_base
        if len(maps) != sheets or len(set(maps.values())) != sheets:
            raise ValueError("ports must be fiber bijections")
        current = [maps[j] for j in current]
        previous = new_base
    if start is None or previous != start:
        raise ValueError("walk must close on the base")
    return tuple(current)


def opposite_port_word(rows):
    """A satisfying source word when the first two literals can always be opposite."""
    adj = defaultdict(list)
    for a, b, _ in rows:
        difference = 1 ^ (a < 0) ^ (b < 0)
        adj[abs(a)].append((abs(b), difference))
        adj[abs(b)].append((abs(a), difference))
    values = {}
    for root in adj:
        if root in values:
            continue
        values[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            for w, difference in adj[v]:
                bit = values[v] ^ difference
                if w in values:
                    if values[w] != bit:
                        return None
                else:
                    values[w] = bit
                    stack.append(w)
    for _, _, c in rows:
        values.setdefault(abs(c), 0)
    return values


def normalized_promise_interval(sites, rows, perfect):
    """Native log2 interval after removing 2**(rows+1) L**rows at t=2**-256."""
    return (0, sites + 3 * rows) if perfect else (-32 * rows, sites - 21 * rows)
