"""Two sufficient marked-bit readers on a collapsed binary affine coset.

The keys of the inventory and the mark use the *same* free bits. Bit zero
is the constant. Neither reader gets a column permutation or a tensor layout.
"""
from collections import Counter
from itertools import groupby, product
from operator import xor
from functools import reduce

from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests


def coordinates(v, basis):
    """Express a linear part in independent bits, returning any remainder."""
    mask = 0
    while v and v.bit_length() in basis:
        row, selector = basis[v.bit_length()]
        v ^= row
        mask ^= selector
    return v, mask


def add(v, basis):
    rem, mask = coordinates(v, basis)
    if rem:
        basis[rem.bit_length()] = rem, mask ^ (1 << len(basis))


def span_cost(counts, mark, stats, limit=None):
    """Exact projected weights plus the per-class minima outside the span."""
    n = sum(counts.values())
    if limit is None:
        limit = n.bit_length()-1
    frequency = Counter()
    for f, copies in counts.items():
        frequency[f >> 1] += copies
    basis = {}
    add(mark >> 1, basis)
    if len(basis) > limit:
        return None
    # Batches make the chosen space independent of order even on ties.
    for size, group in groupby(sorted(frequency, key=frequency.get, reverse=True),
                              key=frequency.get):
        trial = basis.copy()
        for v in group:
            add(v, trial)
            if len(trial) > limit:
                break
        if len(trial) > limit:
            stats["first refused frequency"] = size
            break
        basis = trial
    stats["rank"] = len(basis)
    costs = {}
    residue = 0
    for v in frequency:
        rest, mask = coordinates(v, basis)
        a, b = counts[2*v], counts[2*v+1]
        if rest:
            residue += min(a, b)
        else:
            costs[mask] = b, a
    stats["retained"] = sum(a+b for a, b in costs.values())
    stats["residue"] = residue
    _, pmask = coordinates(mark >> 1, basis)
    low = [n+1, n+1]
    for x in range(1 << len(basis)):
        val = (mark & 1) ^ ((pmask & x).bit_count() & 1)
        total = residue+sum(c[(mask & x).bit_count() & 1] for mask, c in costs.items())
        low[val] = min(low[val], total)
    stats["lower bounds"] = low
    live = [i for i in range(2) if 8*low[i] <= n]
    return live[0] if len(live) == 1 else None


def coeff(a, b, c):
    """Monomial parity mask in symmetric binary trilinear coordinates."""
    return reduce(xor, (1 << sum(ijk) for ijk in product(range(2), repeat=3)
                        if all((x >> i) & 1 for i, x in zip(ijk, (a, b, c)))), 0)


CELLS = Counter(coeff(a, b, c) for a, b, c in product(range(4), repeat=3) if a)


def encoded(slot):
    """All 48 nonomitted cells by full affine value. Omitted cells vanish."""
    out = Counter()
    for mask, copies in CELLS.items():
        value = reduce(xor, (slot[i] for i in range(4) if mask >> i & 1), 0)
        out[value] += copies
    return out


def small_chart(counts, mark, stats):
    """Try the 64-cell chart at k=2D, N=136D. The joint two-bit test is exact."""
    n = sum(counts.values())
    if not n or n % 136:
        return None
    k = n//68
    pool = {0} | {f for f in counts if 2*counts[f] >= k}
    stats.update(pool=len(pool), charts=0)
    surviving = {0, 1}
    for slot in product(sorted(pool), repeat=4):
        need = encoded(slot)
        deficit = sum(max(0, k*m-counts[f]) for f, m in need.items())
        if deficit > 2*k:
            continue
        stats["charts"] += 1
        stats["min deficit"] = min(stats.get("min deficit", deficit), deficit)
        tensor = {u: slot[sum(u)] for u in product(range(2), repeat=3)}
        for b in tuple(surviving):
            if pin_tests(tensor, mark, b) is None:
                surviving.remove(b)
    return next(iter(surviving)) if len(surviving) == 1 else None


def component_cost(counts, mark, stats):
    """After pinning, optimize independent factors of rank at most floor(log N)."""
    n = sum(counts.values())
    p = mark >> 1
    if not p:
        return mark & 1
    basis = {}
    add(p, basis)
    for f in counts:
        add(f >> 1, basis)
    # Make the independent values the unknown bits, with p first. A simultaneous
    # occurrence joins the remaining bits into one factor.
    parent = list(range(len(basis)-1))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def indices(mask):
        while mask:
            yield (mask & -mask).bit_length()-1
            mask &= mask-1

    words = []
    for f, m in counts.items():
        rem, vector = coordinates(f >> 1, basis)
        assert not rem
        mask = vector >> 1
        support = list(indices(mask))
        for j in support[1:]:
            parent[root(j)] = root(support[0])
        words.append((mask, vector & 1, f & 1, m))
    groups = {}
    for mask, coeff_p, const, size in words:
        label = root(next(indices(mask))) if mask else -1
        groups.setdefault(label, []).append((mask, coeff_p, const, size))
    sizes = Counter(root(i) for i in range(len(parent)))
    stats["ranks"] = dict(Counter(sizes.values()))
    if max(stats["ranks"], default=0) > n.bit_length()-1:
        return None
    best = [0, 0]
    for group in groups.values():
        support = sorted({j for mask, *_ in group for j in indices(mask)})
        for p_value in range(2):
            optimum = n+1
            for y in range(1 << len(support)):
                x = sum(((y >> i) & 1) << j for i, j in enumerate(support))
                cost = sum(m for mask, c, b, m in group
                           if ((x & mask).bit_count()+c*p_value+b) & 1)
                optimum = min(optimum, cost)
            best[p_value ^ (mark & 1)] += optimum
    stats["minimum"] = best
    live = [i for i in range(2) if 8*best[i] <= n]
    return live[0] if len(live) == 1 else None
