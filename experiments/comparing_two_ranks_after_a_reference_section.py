"""Check the two charges separately and exercise an actual signed dead AND."""

from collections import Counter
from functools import reduce

import z3
from charging_affine_conditions_on_a_first_dead_fragment import (
    FULL,
    Gates,
    Graph,
    affine,
    implies,
    points,
    words,
)


def dim(space):
    k = space.bit_count()
    assert k and k & (k - 1) == 0
    return k.bit_length() - 1


def cosets(V, U):
    remaining = V
    while remaining:
        a = (remaining & -remaining).bit_length() - 1
        cell = sum(1 << (x ^ a) for x in points(U))
        assert not cell & ~remaining
        remaining ^= cell
        yield cell


def two_ranks(n):
    # Work in primal coordinates around the sample. K and U are
    # directions of the hidden section and reference. E freezes all
    # sample ones. F freezes only those exposed in the pivot search.
    v = (1 << (1 << n)) - 1
    coord = [sum(1 << x for x in points(v) if not x & z) for z in points(v)]
    spaces = list(affine(n, 0))
    count = Counter()
    failing = 0
    for mark in points(v):
        E = coord[mark]
        for fixed in points(v):
            if fixed & ~mark:
                continue
            F = coord[fixed]
            for U in spaces:
                cells = list(cosets(F, F & U))
                good = all(c & E for c in cells)
                assert good == (dim(F) + dim(E & U) == dim(F & U) + dim(E))
                for K in spaces:
                    t = n - dim(U) - dim(K) + dim(K & U)
                    h = n - dim(K)
                    rho = dim(E) - dim(E & K)
                    rho2 = dim(E & U) - dim(E & U & K)
                    D = rho - rho2
                    possible = sum(bool(c & E & K) for c in cells)
                    assert 0 <= D <= rho <= h and 0 <= t <= h
                    assert dim(F & U) - dim(F & U & K) + t <= h
                    if not good:
                        assert possible * (1 << D) < len(cells)
                        failing += 1
                        continue
                    assert possible * (1 << D) == len(cells)
                    count[(D > t) - (D < t)] += 1
                    # On every allowed sign, both costs are translation invariant.
                    for c in cells:
                        if c & E & K:
                            assert dim(c) - dim(c & K) + t <= h
                            assert dim(c & E) - dim(c & E & K) == rho2
    assert min(count[i] for i in (-1, 0, 1)) > 0 and failing > 0
    print(
        "F2 dimension",
        n,
        "D below/equal/above t",
        [count[i] for i in (-1, 0, 1)],
        "without pivot condition",
        failing,
    )


def ranks_of_product():
    W = words(4)
    ones = list(points(W[0]))
    assert min(ones) > 5
    d = Gates(32)
    prod = [d.meet(d.var(i), d.var(i + 3)) for i in range(3)]
    zero = 1 ^ reduce(d.xor, prod)
    last = d.all(d.var(i) for i in ones[1:])
    heads = [d.meet(d.var(ones[0]), z) for z in (zero, zero ^ 1)]
    tags = [d.meet(h, last) for h in heads]
    tests = [d.all(d.var(i) for i in points(w)) for w in W[1:]]
    g = Graph(d, d.any(tags + tests))
    V = [z3.Bool(f"x{i}") for i in range(32)]
    source = [z3.BoolVal(False), z3.BoolVal(True)]
    for x in V:
        source.extend((x, z3.Not(x)))
    sat = z3.Or([z3.And([V[i] for i in points(w)]) for w in W])
    vals = g.eval(source)
    assert implies(z3.BoolVal(True), vals[g.out] == sat)
    assert all(implies(vals[z], sat) for z in tags)
    # No proper input of either joint conjunction is already dead.
    low = set(tags)
    for i in reversed(g.labels):
        if i in low and i in g.rows:
            low.update(g.rows[i])
    for i in low - set(tags):
        assert not implies(vals[i], sat)

    data = [0, FULL]
    for i in range(32):
        word = (
            sum(1 << x for x in range(64) if x >> i & 1)
            if i < 6
            else FULL
            if i in ones
            else 0
        )
        data.extend((word, FULL ^ word))
    truth = g.eval(data)
    Z = truth[zero]
    assert Z == sum(1 << x for x in range(64) if (x & (x >> 3)).bit_count() % 2 == 0)
    assert truth[tags[0]] == Z and truth[tags[1]] == FULL ^ Z
    assert truth[g.out] == FULL and all(not truth[t] for t in tests)
    directions = list(affine(6, 0))
    good = [a for a in directions if not a & ~Z]
    assert max(map(dim, good)) == 3
    graphs = []
    for choice in range(8):
        A = [0, 0, 0]
        for i, (a, b) in enumerate(((0, 1), (0, 2), (1, 2))):
            if choice >> i & 1:
                A[a] ^= 1 << b
                A[b] ^= 1 << a
        graph = sum(
            1 << (x | (reduce(int.__xor__, [A[i] for i in points(x)], 0) << 3))
            for x in range(8)
        )
        assert graph in good
        graphs.append(graph)
    assert len(set(graphs)) == 8
    proper = 0
    for a in graphs:
        for b in directions:
            if b == a or a & ~b:
                continue
            assert 2 * (b & ~Z).bit_count() == b.bit_count() - 8
            assert 4 * (b & ~Z).bit_count() >= b.bit_count()
            proper += 1

    # Average pair intersections weighted by all eight distinct sections.
    # Work with the excess times eight to avoid rounding.
    overlap = Counter()
    for a in graphs:
        scores = []
        for b in graphs:
            t = dim(a & b)
            assert (1 << t) * a.bit_count() * b.bit_count() == (a & b).bit_count() * 64
            overlap[t] += 1
            scores.append(1 << t)
        assert (sum(scores) - 8) * 64 >= (FULL ^ Z).bit_count() * 8
    print(
        "literal product",
        g.summary,
        len(directions),
        len(good),
        len(graphs),
        proper,
        sorted(overlap.items()),
    )


if __name__ == "__main__":
    two_ranks(3)
    two_ranks(4)
    ranks_of_product()
