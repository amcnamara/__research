"""Ordered path cuts can be disjoint. Test both incomplete-cut failures."""

from itertools import permutations
from math import comb

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner
from cutting_a_false_acceptance_without_copying_the_shared_circuit import (
    Gates,
    Graph,
    implies,
)


def words(v):
    c = [decode_corner(v, j) for j in range(8 * comb(v, 3))]
    return [
        sum(
            1 << i
            for i, s in enumerate(c)
            if not any((x >> (abs(u) - 1)) & 1 == int(u > 0) for u in s)
        )
        for x in range(1 << v)
    ]


def outside(g, source, stop):
    """Reachable from a positive literal without touching a specified set."""
    live = {source} - stop
    for k, (a, b) in g.rows.items():
        if k not in stop and (a in live or b in live):
            live.add(k)
    return live


def two_cuts(v, i, j, W):
    d = Gates(8 * comb(v, 3))

    def word(w):
        return d.all(d.var(u) for u in range(d.n) if (w >> u) & 1)

    # First two clauses are different corners on one underlying triple.
    # Split each class into two nonempty classes of witnesses.
    def split(u):
        terms = [word(w ^ (1 << u)) for w in W if w & (1 << u)]
        assert len(terms) >= 2
        return [d.any(terms[b::2]) for b in (0, 1)]

    b, c = split(i), split(j)
    p, r = ([d.meet(d.var(u), f) for f in fs] for u, fs in ((i, b), (j, c)))
    fixed = d.any(word(w) for w in W if not w & ((1 << i) | (1 << j)))
    h = d.join(*r)
    # The extra disjunct in high[0] is killed by the outer test.
    high = (d.any([h, p[0], b[0] ^ 1]), d.join(h, p[1]))
    k = d.meet(*high)
    answer = d.any(
        [
            fixed,
            r[0],
            d.meet(k, r[0] ^ 1),
            d.all([high[0], high[1] ^ 1, b[0]]),
            d.meet(high[1], high[0] ^ 1),
        ]
    )
    g = Graph(d, answer)
    for src, block in [(d.var(i), high), (d.var(j), r)]:
        assert answer not in outside(g, src, set(block))
        for a in (*block, h, k):
            assert answer in outside(g, src, {a})
    assert h in g.rows and k in g.rows
    return g, h, k, r, high


def all_four():
    W = words(4)
    V = [z3.Bool(f"x{u}") for u in range(32)]
    T = z3.Or([z3.And([V[i] for i in range(32) if w & 1 << i]) for w in W])
    src = [z3.BoolVal(False), z3.BoolVal(True)]
    for x in V:
        src.extend([x, z3.Not(x)])
    count = 0
    for i, j in permutations(range(8), 2):

        def plug(f, u, v, i=i, j=j):
            return z3.substitute(f, (V[i], z3.BoolVal(u)), (V[j], z3.BoolVal(v)))

        g, h, k, r, high = two_cuts(4, i, j, W)
        s = g.eval(src)
        assert implies(z3.BoolVal(True), s[g.out] == T)
        assert all(
            implies(s[a], s[h]) and implies(s[k], s[b])
            for a, b in zip(r, high, strict=True)
        )
        assert implies(s[h], s[k])
        on = z3.And(
            z3.Not(plug(T, False, False)), plug(T, True, True), z3.Not(V[i]), V[j]
        )
        assert implies(on, z3.And(s[h] == T, s[k] == T))
        # Missing the low path through r[0], or the high path through high[1].
        assert not implies(on, s[r[1]] == T)
        assert not implies(on, s[high[0]] == T)
        # Interchanging the two corners also fails.
        wrong = plug(on, False, True)
        assert not implies(wrong, plug(s[h] == T, True, False))
        count += 1
    print("full-input ordered comparisons, neither name dominates", count)


def third_position():
    v = 6
    W = words(v)
    n = 8 * comb(v, 3)
    bad = [sum(1 << x for x, w in enumerate(W) if w & (1 << i)) for i in range(n)]
    total = admitted = 0
    for j, k in permutations(range(1, n), 2):
        total += 1
        # The low word must falsify both j and k and satisfy clause zero.
        mask = bad[j] & bad[k] & ~bad[0]
        if not mask:
            continue
        admitted += 1
        first = bad[0] & ~bad[k]
        assert first
        a, b = ((z & -z).bit_length() - 1 for z in (first, mask))
        allow = W[a] | W[b]
        # Forbid every corner outside the union. Only the two words remain.
        assert [z for z, w in enumerate(W) if not w & ~allow] == sorted([a, b])

        def sat(i_on, j_on, k_on, allow=allow, j=j, k=k):
            free = allow & ~(int(not i_on) | int(not j_on) << j | int(not k_on) << k)
            return any(not w & ~free for w in W)

        for flag in [False, True]:
            assert sat(True, True, flag)
            assert not sat(False, False, flag)
            assert sat(False, True, flag) == flag
    print(
        "pivot programs at six variables, first label fixed by symmetry",
        total,
        admitted,
        total - admitted,
    )

    # Every disjoint third position forces actual positive paths to both names.
    count = 0
    for i, j in permutations(range(8), 2):
        g, h, k, _, _ = two_cuts(v, i, j, W)
        for a in range(n - 8, n):
            assert bad[j] & bad[a] & ~bad[i]
            assert {h, k} <= outside(g, g.d.var(a), set())
            count += 1
    print("positive third paths through split choices", count)


if __name__ == "__main__":
    all_four()
    third_position()
