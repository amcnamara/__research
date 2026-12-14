"""A compressed prefix-to-suffix test for ordered double flags.

Inputs use two_affine_guards_and_a_single_readout. The supplied order puts
each flag before every bit it reads. A cover meets pairs of *tail* forms.
"""

from itertools import combinations

from readout_frontier import basis_insert, guard, moments
from two_affine_guards_and_a_single_readout import legal, profile


def reduce_mask(x, echelon):
    for bit, mask in echelon.items():
        if x & bit:
            x ^= mask
    return x


def extend(echelon, x):
    x = reduce_mask(x, echelon)
    if not x:
        return echelon
    pivot = x & -x
    new = {bit: mask ^ x if mask & pivot else mask for bit, mask in echelon.items()}
    new[pivot] = x
    return new


def covering_space(planes, budget):
    """The binary three-way cover search of affine-selector-fourier-groups."""
    def search(current):
        for a, b in planes:
            options = (a, b, a ^ b)
            if any(not reduce_mask(m, current) for m in options):
                continue
            if len(current) == budget:
                return None
            for m in options:
                found = search(extend(current, m))
                if found is not None:
                    return found
            return None
        return current
    return search({})


def cover(rows, budget):
    profile(rows)
    planes = [(r[0][0], r[1][0]) for r in rows if len(r) == 2]
    for price in range(min(len(planes), budget)+1):
        current = covering_space(planes, price)
        if current is not None:
            return current
    return None


def chart(i, n, space, cap):
    """All values on live rows, times the low ordinary coordinate moments."""
    live = [m for bit, m in space.items() if bit >= 1 << i]
    ordinary = [1 << j for j in range(i, n) if 1 << j not in space]
    width = cap-len(live)
    masks = [sum(s) for d in range(min(len(ordinary), width)+1)
             for s in combinations(ordinary, d)]
    return live, masks


def key(live, x):
    return sum(((x & mask).bit_count() & 1) << j for j, mask in enumerate(live))


def basis(rows, k, budget, audit=None):
    """Return actual words spanning all feasible order-k Boolean moments.

    None means the parameter budget was exceeded. An optional audit is
    called on every processed suffix before forgetting the pivots.
    """
    space = cover(rows, budget)
    if space is None:
        return None
    n, cap = len(rows), k + len(space)
    words = [0]
    for i in reversed(range(n)):
        live, masks = chart(i, n, space, cap)
        by_key = {}
        new = []
        for x in words:
            for active in (0, 1):
                if active and not all(guard(x, a) for a in rows[i]):
                    continue
                y = x | active << i
                pivots = by_key.setdefault(key(live, y), {})
                if basis_insert(pivots, moments(y, masks)):
                    new.append(y)
        words = new
        if audit:
            audit(i, live, masks, words)
    return words


def solve(rows, tests, budget):
    words = basis(rows, len(tests), budget)
    if words is None:
        return 'outside'
    for x in words:
        if all(guard(x, a) for a in tests):
            assert legal(x, rows)
            return x
    return None
