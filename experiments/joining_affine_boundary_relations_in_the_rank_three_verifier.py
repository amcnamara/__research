"""Coset joins for Boolean support and integer counts, plus native-bank checks."""

from itertools import combinations
from random import Random

from isolated_words_from_private_linear_fibers import apply, basis, kernel
from which_terminal_tables_survive_symmetric_rank_two_elimination import realizable


def normal(x, rows):
    for row in sorted(rows, key=lambda v: v & -v):
        if x & (row & -row):
            x ^= row
    return x


def span(rows):
    out = [0]
    for row in rows:
        out += [x ^ row for x in out]
    return out


def compress(rows, weights):
    if not weights:
        return [], {}
    anchor = next(iter(weights))
    periods = [anchor ^ other for other in weights
               if all(weights.get(x ^ anchor ^ other) == value for x, value in weights.items())]
    full = basis([*rows, *periods])
    return full, {normal(x, full): v for x, v in weights.items()}


def linear_solver(rows, n):
    pivots = {}
    for i in range(n):
        rhs, x = apply(rows, 1 << i), 1 << i
        while rhs:
            pivot = rhs & -rhs
            if pivot not in pivots:
                pivots[pivot] = rhs, x
                break
            v, y = pivots[pivot]
            rhs, x = rhs ^ v, x ^ y

    def solve(rhs):
        x = 0
        while rhs:
            pivot = rhs & -rhs
            if pivot not in pivots:
                return None
            v, y = pivots[pivot]
            rhs, x = rhs ^ v, x ^ y
        return x
    return solve


def join(left, right, s, a, b, counting):
    """Each child has the same s shared sites first, then a or b external sites."""
    lp, lw = left
    rp, rw = right
    lh, rh = kernel(lp, s+a), kernel(rp, s+b)
    mask = (1 << s)-1
    checks = lh + [(r & mask) | ((r & ~mask) << a) for r in rh]
    find = linear_solver(checks, s+a+b)
    directions = kernel(checks, s+a+b)
    projected = basis(z >> s for z in directions)
    multiplicity = 1 << (len(directions)-len(projected))
    weights = {}
    for l, v in lw.items():
        left_rhs = apply(lh, l)
        for r, w in rw.items():
            z = find(left_rhs | (apply(rh, r) << len(lh)))
            if z is not None:
                key = normal(z >> s, projected)
                weights[key] = weights.get(key, 0) + v*w*multiplicity if counting else 1
    return compress(projected, weights)


def expand(table):
    directions, weights = table
    return {w ^ h: v for h in span(directions) for w, v in weights.items()}


def random_joins(rng):
    for _ in range(140):
        s, a, b = (rng.randrange(1, 4) for _ in range(3))
        left, right = ({x: v for x in range(1 << (s+n)) if (v := rng.randrange(4))}
                       for n in (a, b))
        for counting in (False, True):
            def initial(d):
                return compress([], d if counting else dict.fromkeys(d, 1))
            actual = join(initial(left), initial(right), s, a, b, counting)
            expected = {}
            for x in range(1 << a):
                for y in range(1 << b):
                    v = sum(left.get((x << s) | z, 0) * right.get((y << s) | z, 0)
                            for z in range(1 << s))
                    if v:
                        expected[x | (y << a)] = v if counting else 1
            assert expand(actual) == expected


def prefix_chain(n):
    # Each site uses [incoming flag, three equal outputs, outgoing flag].
    site = compress([], {0: 1, 17: 1, 30: 1})
    current = ([], {0: 1})
    for j in range(n):
        directions, weights = join(current, site, 1, 3*j, 4, True)
        # Move final flag to the low position ahead of the emitted boundary.
        top = 3*j+3
        def rotate(x):
            return ((x & ((1 << top)-1)) << 1) | (x >> top)
        rows = basis(rotate(r) for r in directions)
        current = rows, {normal(rotate(x), rows): v for x, v in weights.items()}
        assert len(current[1]) <= j+2
    final = join(current, ([1], {0: 1}), 1, 3*n, 0, True)
    assert final == ([], {w: 1 for w in [0, *(7 << (3*i) for i in range(n))]})
    # Against an affine bank with one terminal pin and all other coordinates free.
    chosen = n//2
    free = [1 << j for j in range(3*n) if j != 3*chosen]
    required = 1 << (3*chosen)
    tested = join(final, (free, {required: 1}), 3*n, 0, 0, True)
    assert tested == ([], {0: 1})
    words = [w for w in final[1] if normal(w ^ required, free) == 0]
    assert words == [7 << (3*chosen)]
    return len(final[1])


def bank_controls():
    exact = realizable(3)
    seen = set()
    for columns in range(1 << 9):
        h = [(columns >> (3*i)) & 7 for i in range(3)]
        v = set(span(kernel(h, 3)))
        key = tuple(sorted(v))
        if key in seen:
            continue
        seen.add(key)
        v2 = basis(w for w in v if w.bit_count() <= 2)
        for b in range(8):
            allowed = {b ^ w for w in v}
            quotient = {normal(w, v2) for w in allowed}
            for representative in quotient:
                mask = sum(1 << (representative ^ s) for s in span(v2))
                assert mask in exact
            for table in exact:
                support = [i for i in range(8) if table >> i & 1]
                if set(support) <= allowed:
                    assert len({normal(w, v2) for w in support}) <= 1
    return len(seen)


def first_saturation():
    n = 3
    edge_set = list(range(n*n))
    tested = 0
    for size in range(n*n+1):
        for test in combinations(edge_set, size):
            centers = [[e for e in test if (e//n if side == 0 else e % n) == i]
                       for side in (0, 1) for i in range(n)]
            if max(map(len, centers)) == n:
                continue
            for i, incident in enumerate(centers):
                if len(incident) < 2:
                    continue
                side, vertex = divmod(i, n)
                vary = [vertex+n*side] + [(e % n+n if side == 0 else e//n) for e in incident]
                weight = {}
                for bits in range(1 << len(vary)):
                    word = (1 << (2*n))-1
                    for j, pos in enumerate(vary):
                        if not (bits >> j & 1):
                            word ^= 1 << pos
                    if all(((word >> (e//n)) | (word >> (n+e%n))) & 1 for e in test):
                        weight[bits] = 1
                assert len(weight) == (1 << len(incident))+1
                assert compress([], weight)[0] == []
                tested += 1
    return tested


def optimum_over_trees(n):
    # DP enumerates every last split into one bank subtree and an OR-only sibling.
    costs = [1]
    for mask in range(1, 1 << (n*n)):
        tested = [e for e in range(n*n) if mask >> e & 1]
        edges = [(e//n, n+e%n) for e in tested]
        degree = [sum(i in edge for edge in edges) for i in range(2*n)]
        visible = [(i, j) for i, j in edges if degree[i] < n and degree[j] < n]
        active = sorted({v for edge in visible for v in edge})
        conditions = [(active.index(i), active.index(j)) for i, j in visible]
        support = sum(all(((w >> i) | (w >> j)) & 1 for i, j in conditions)
                      for w in range(1 << len(active)))
        # Every active edge projects to exactly the three OR patterns.
        best = 3**len(edges)
        part = mask
        while part:
            best = min(best, max(3**part.bit_count(), costs[mask ^ part]))
            part = (part-1) & mask
        costs.append(max(support, best))
    formula = min(max(3**r, 2**(n-r)+1) for r in range(1, n+1))
    assert costs[-1] == formula
    return formula


def main():
    random_joins(Random(72151))
    cosets = prefix_chain(36)
    codes = bank_controls()
    stars = first_saturation()
    print(f'280 support/count joins; {cosets} cosets on 108 exposed sites and one recovered native word.')
    print(f'All {codes} three-site binary subspaces, all translates and all contained symmetric tables.')
    optima = [optimum_over_trees(n) for n in (1, 2, 3)]
    print(f'All-tree minimum support list sizes on complete bipartite sizes 1, 2, 3: {optima}.')
    print(f'{stars} pre-saturation stars cut from the complete native bipartite clause family.')


if __name__ == '__main__':
    main()
