"""Two observable core degrees identify each checked coordinate without consuming a pivot row."""

from collections import deque


def butterfly_slots(bits):
    if bits < 2:
        raise ValueError("the binary rotation scaffold needs at least two levels")
    words = 1 << bits
    n = bits*words
    first, second = [], []
    for u in range(n):
        j, x = divmod(u, words)
        layer = ((j+1) % bits)*words
        first.append(layer+x)
        second.append(layer+(x ^ (1 << j)))
    return list(range(n)), first, second


def disjoint_slots(n, count, rng, protected=()):
    """Preserve each permutation while removing repeated core contacts within one pivot."""
    if n <= 2*(count-1) or len(protected) > count:
        raise ValueError("need room to switch a conflicting slot")
    columns = []
    used = [set() for _ in range(n)]
    swaps = 0
    for j in range(count):
        col = list(protected[j]) if j < len(protected) else rng.sample(range(n), n)
        if j < len(protected) and sorted(col) != list(range(n)):
            raise ValueError("protected slots must be permutations")
        for i in range(n):
            if col[i] not in used[i]:
                continue
            if j < len(protected):
                raise ValueError("protected columns repeat a received contact")
            partner = next(q for q in range(n) if col[q] not in used[i] and col[i] not in used[q])
            col[i], col[partner] = col[partner], col[i]
            swaps += 1
        for i, c in enumerate(col):
            used[i].add(c)
        columns.append(col)
    return columns, swaps


def undiluted_host(n, layers, rng, *, scaffold_bits=None):
    if layers < 1:
        raise ValueError("at least one layer of each type is required")
    protected = butterfly_slots(scaffold_bits) if scaffold_bits is not None else ()
    if protected and len(protected[0]) != n:
        raise ValueError("the scaffold needs exactly b times 2^b components in each pool")
    stars = []
    repairs = 0
    for layer in range(layers):
        for r in (0, 1):
            low = 7-r
            fixed = layer == 0 and r == 0 and bool(protected)
            a, n_a = disjoint_slots(n, 2*low, rng, protected if fixed else ())
            b, n_b = disjoint_slots(n, 30-2*low, rng, [range(n)] if fixed else ())
            repairs += n_a+n_b
            columns = a[:low]+b[:15-low]+a[low:]+b[15-low:]
            shifts = [0]*low+[n]*(15-low)
            for i in range(n):
                stars.append((r, tuple(col[i]+offset for col, offset in zip(columns, shifts*2))))
    return stars, repairs


def scaffold_distances(bits):
    """Directed routing in the prescribed subgraph, measured in core-to-core transitions."""
    base, first, second = butterfly_slots(bits)
    largest = 0
    for root in base:
        distances = {root: 0}
        boundary = deque([root])
        while boundary:
            u = boundary.popleft()
            for v in (first[u], second[u]):
                if v not in distances:
                    distances[v] = distances[u]+1
                    boundary.append(v)
        if len(distances) != len(base):
            raise ArithmeticError("a core is unreachable in the butterfly")
        largest = max(largest, max(distances.values()))
    return largest
