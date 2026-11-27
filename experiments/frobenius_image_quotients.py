"""Tagged scalar-image synthesis and the separator degree of orientation clauses."""

from itertools import combinations

from cyclic_euler_norms import bits, compile_cyclic, frob, shift, times
from cyclic_quotient_descent import binpow, divide, mul


def synthesize(columns, target):
    pivots = {}
    for j, col in enumerate(columns):
        picks = 1 << j
        while col and col.bit_length() in pivots:
            row, label = pivots[col.bit_length()]
            col ^= row
            picks ^= label
        if col:
            pivots[col.bit_length()] = col, picks
    picks = 0
    while target:
        if target.bit_length() not in pivots:
            return None
        row, label = pivots[target.bit_length()]
        target ^= row
        picks ^= label
    return picks


def first_tagged_order(n, clauses, r, lower_bound, verify_dense):
    f, length, d, _ = compile_cyclic(n, clauses)
    assert length % r == 0 and f.bit_count() >= lower_bound
    powers = [f]
    for _ in range(1, d):
        powers.append(frob(powers[-1], length))
    for w in [1, 2]:
        labels, cols = [], []
        for e in range(1, 1 << d):
            if e.bit_count() > w:
                continue
            val = 1
            for i in bits(e):
                val = times(val, powers[i], length)
            for j in range(r):
                labels.append((e, (length // r) * j))
                cols.append(shift(val, labels[-1][1], length))
        chosen = synthesize(cols, 1)
        if chosen is None:
            continue
        if verify_dense:
            b = (1 << length) | 1
            q = 1 << d
            u = 0
            for i in bits(chosen):
                e, power_of_x = labels[i]
                u ^= binpow(f, e - 1, 1, mul) << power_of_x
            D, r1 = divide(1 ^ mul(f, u), b)
            h = 1 ^ binpow(f, q - 1, 1, mul)
            c, r2 = divide(mul(f, h), b)
            assert r1 == r2 == 0 and mul(b, mul(h, D) ^ mul(c, u)) == h
        return w
    return None


def components(n, edges):
    adj = [set() for _ in range(n)]
    for v, w in edges:
        adj[v].add(w)
        adj[w].add(v)
    todo = set(range(n))
    while todo:
        stack = [todo.pop()]
        members = set(stack)
        while stack:
            v = stack.pop()
            fresh = adj[v] & todo
            members.update(fresh)
            todo -= fresh
            stack.extend(fresh)
        yield members


def theoretical_threshold(n, edges):
    sizes = []
    for comp in components(n, edges):
        local = [(v, w) for v, w in edges if v in comp]
        if len(local) != len(comp) - 1:
            continue
        sizes.append(max(mask.bit_count() for mask in range(1 << n)
                         if all(i in comp for i in bits(mask))
                         and all((mask & ((1 << v) | (1 << w))).bit_count() < 2 for v, w in local)))
    return min(sizes) if sizes else None


def exact_threshold(n, edges):
    images = set()
    for word in range(1 << len(edges)):
        sinks = (1 << n) - 1
        for i, edge in enumerate(edges):
            sinks &= ~(1 << edge[(word >> i) & 1])
        images.add(sinks)
    if 0 in images:
        return None
    images = sorted(images)
    for w in range(1, n + 1):
        cols = [sum(((x & term) == term) << i for i, x in enumerate(images))
                for term in range(1, 1 << n) if term.bit_count() <= w]
        if synthesize(cols, (1 << len(images)) - 1) is not None:
            return w
    raise AssertionError("finite nonzero image has a separator")


def check():
    tested = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [pairs[i] for i in bits(mask)]
            assert theoretical_threshold(n, edges) == exact_threshold(n, edges)
            tested += 1
    one = first_tagged_order(1, [[1], [-1]], 5, 12, True)
    two = first_tagged_order(2, [[1], [-1, 2], [-2]], 11, 140, False)
    assert (one, two) == (1, 2)
    return tested, (one, two)


if __name__ == "__main__":
    tested, orders = check()
    print(f"{tested} orientation graphs, raw CE tagged orders {orders}, one full ordinary quotient identity")
