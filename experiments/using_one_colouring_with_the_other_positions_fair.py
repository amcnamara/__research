"""Finite controls for the mixed graph/bit comparison.

The small graph threshold here is triangle containment on four vertices.
At that order a graph with no triangle is bipartite.  The growing
sandwich function and the robust sunflower theorem are external.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

import z3
from charging_affine_conditions_on_a_first_dead_fragment import (
    Gates,
    Graph,
    Permissions,
    affine,
    points,
    public,
)
from comparing_two_ranks_after_a_reference_section import dim


def ranks():
    n = 4
    all_points = tuple(range(1 << n))
    spaces = list(affine(n, 0))
    sub = [sum(1 << z for z in all_points if z & mark == 0) for mark in all_points]

    def rank(space, domain):
        return dim(domain) - dim(space & domain)

    def proj(space, block):
        return {x & block for x in points(space)}

    report = Counter()
    for b in all_points[1:-1]:
        F = sub[b]
        for K in spaces:
            full = rank(K, F) == rank(K, sub[0])
            assert full == (len(proj(K, b)) == 2 ** b.bit_count())
            for y in all_points:
                E = sub[y]
                keep = rank(K, E & F) == rank(K, E)
                assert keep == (proj(K & E, b) == proj(E, b))
                if not full:
                    if keep:
                        report["effective alone"] += 1
                    continue
                if not keep:
                    report["full alone"] += 1
                    if b & ~y not in proj(E & K, b):
                        report["ones lost"] += 1
                    continue
                report["admitted"] += 1
                assert b & ~y in proj(E & K, b)
                # Even a mixed affine fibre must have a constant length
                # over all exceptional values. Check at a nonzero offset.
                sizes = Counter((x ^ y) & b for x in points(K))
                assert len(sizes) == 2 ** b.bit_count()
                assert set(sizes.values()) == {(K & F).bit_count()}
            if not full:
                continue
            for U in spaces:
                if rank(U, F) != rank(U, sub[0]):
                    continue
                joined = {(x ^ z) for x in points(K & F) for z in points(U & F)}
                t = dim(F) - (len(joined).bit_length() - 1)
                assert t == rank(K, sub[0]) - rank(K, U & F)
                old = rank(K, sub[0]) - rank(K, U)
                assert t >= old
                report["full pairs"] += 1
                if t > old:
                    report["strict"] += 1
                    if old == 0:
                        report["new common form"] += 1
    assert (
        report["ones lost"] and report["effective alone"] and report["new common form"]
    )
    print("four-bit slices", dict(report))


def mixed():
    # A vertex set and an ordinary-switch set per term. Every term
    # meets the other ones, beyond the common vertex. Ordinary choices
    # and the colouring can each separately block a term.
    V = range(7)
    Q = 7
    ordinary = range(3)
    petals = [((0, 1 + i, 4 + j), (i,)) for i in ordinary for j in ordinary if i != j]
    # Uniform colouring given colour 0 at the common vertex.
    masks = Counter()
    for tail in product(range(Q), repeat=len(V) - 1):
        c = (0, *tail)
        good = sum(
            (len({c[v] for v in row}) == len(row)) << j
            for j, (row, _) in enumerate(petals)
        )
        masks[good] += 1

    def active(z):
        return [j for j, (_, s) in enumerate(petals) if all(z >> i & 1 for i in s)]

    def miss(js):
        guard = sum(1 << j for j in set(js))
        return Fraction(sum(v for m, v in masks.items() if not m & guard), Q**6)

    # Naive independence would undercount failures even given the core.
    marginal = miss([0])
    assert marginal == 1 - Fraction((Q - 1) * (Q - 2), Q * Q)
    assert miss(range(len(petals))) > marginal ** len(petals)

    # The actual conditional bound, using the *number of pairs*,
    # is stronger than the a^2 from the argument in the note.
    t = 2
    total = 0
    missing = 0
    fails = 0
    codes = set()
    for z in range(8):
        candidate = active(z)
        for order in product(range(t), repeat=6):
            total += 1
            rows = []
            for i in range(t):
                chosen = next(
                    (
                        j
                        for j in candidate
                        if all(order[u - 1] == i for u in petals[j][0] if u)
                    ),
                    None,
                )
                if chosen is None:
                    missing += 1
                    break
                rows.append(chosen)
            else:
                assert len(set(rows)) == t
                err = miss(rows)
                assert err <= Fraction(3, Q) ** t
                codes.add(tuple(rows))
                fails += err

    exact = sum(miss(active(z)) for z in range(8)) / 8
    # Robust sunflower sampling at 1/t, independently on the 6 vertices
    # and the three fair bits. The same bits are reused across both bins.
    eps = Fraction(
        sum(
            not any(
                all(m >> (u - 1) & 1 for u in row if u)
                for j, (row, _) in enumerate(petals)
                if j in active(z)
            )
            for z in range(8)
            for m in range(64)
        ),
        512,
    )
    assert Fraction(missing, total) <= t * eps
    assert exact <= (missing + fails) / total <= t * eps + Fraction(3, Q) ** t
    print(
        "mixed",
        len(codes),
        "disjoint selections",
        total - missing,
        "good bin draws",
        "actual miss",
        exact,
        "all ordinary bits fixed one",
        miss(range(6)),
        "false product",
        marginal**6,
    )


def survive(table, pool, required, w):
    # All allowed partial answers on w names, including all actual gates.
    # Keep restrictions and require simultaneous one-name extensions.
    groups = {}

    def visit(prefix, last, mask):
        if not mask:
            return
        groups[prefix] = []
        if len(prefix) == w:
            return
        for j in range(last + 1, len(table)):
            for b in (1,) if j in required else (0, 1):
                visit(prefix + ((j, b),), j, mask & (table[j] if b else ~table[j]))

    visit((), -1, pool)
    if () not in groups:
        return False
    for state in groups:
        for j, (name, _) in enumerate(state):
            groups[state[:j] + state[j + 1 :]].append((name, state))
    valid = set(groups)
    while True:
        keep = set()
        for state in valid:
            if any(state[:j] + state[j + 1 :] not in valid for j in range(len(state))):
                continue
            if len(state) < w and len(
                {i for i, child in groups[state] if child in valid}
            ) + len(state) < len(table):
                continue
            keep.add(state)
        if () not in keep:
            return False
        if keep == valid:
            return True
        valid = keep


def signed_cover(v, fixed, terms, bits, triangle, source):
    # Same order as the copied-switch comparison, now a genuine face.
    # The six forbidden corners fix 18 and 19, leaving 17 free.
    guard = fixed | {
        public(v, (s, a, b))
        for s, a, b in product([17, -17], [18, -18], [19, -19])
        if (a, b) != (18, 19)
    }
    assert len(guard) == 20
    ports = [public(v, (-1 - i, 18, 19)) for i in range(12)]
    assert guard.isdisjoint(ports)
    n = 8 * comb(v, 3)
    unused = set(range(n)) - guard - set(ports)
    byte = set(range(8))
    assert byte <= unused

    P = Permissions(v)
    query = [z3.Bool(f"read_{i}") for i in range(12)]
    check = z3.Solver()
    check.add(P.install(guard))
    for gate, key in zip(query, ports, strict=True):
        check.add(z3.Or(gate, *P.install([key])))
    for z in range(4096):
        answer = check.check(
            *(g if z >> i & 1 else z3.Not(g) for i, g in enumerate(query))
        )
        assert answer == (z3.sat if triangle >> z & 1 else z3.unsat)
    P.check(guard | byte, False)

    d = Gates(n)
    fixed_zero = d.any(d.var(i) for i in sorted(guard))
    fixed_one = d.all(d.var(i) for i in sorted(unused))
    test = d.meet(fixed_zero ^ 1, fixed_one)
    edge = [d.join(*map(d.var, ports[2 * i : 2 * i + 2])) for i in range(6)]
    f = d.any(d.all(edge[i] for i in t) for t in terms)
    simple = d.join(fixed_zero, f)
    off = d.meet(test ^ 1, simple)
    dead = d.meet(test, f)
    answer = d.join(off, dead)
    graph = Graph(d, answer)
    assert answer in graph.rows and set(graph.rows[answer]) == {off, dead}
    assert set(graph.rows[dead]) == {test, f}
    mask = (1 << 4096) - 1

    def values(A, B, raw):
        x = [B] * n
        for i in guard:
            x[i] = A
        for i, b in zip(ports, raw, strict=True):
            x[i] = b
        return d.evaluate(x, mask)

    # All four values of the two aggregate predicates and all 4096
    # switch assignments. These are the only inputs to the wrapper.
    for a, b in product([0, mask], repeat=2):
        vals = values(a, b, bits)
        assert vals[answer] == vals[simple] == a | triangle
        assert vals[dead] == (mask ^ a) & b & triangle
    on = values(0, mask, bits)
    zero = values(0, mask, [0] * 12)
    damaged = values(0, 0, bits)
    assert not zero[answer] and damaged[answer] == triangle
    assert on[off] == 0 and on[dead] == triangle
    for name in graph.labels:
        if name < dead:
            assert not (on[name] & triangle & ~(zero[name] | damaged[name]))
    assert zero[test] == mask and damaged[f] == triangle

    # Every extra name on the face has a constant, a repeated or a
    # complemented reading, even when we keep both polarities.
    old = {0, mask, *source}
    old |= {mask ^ val for val in old}
    assert all(on[name] in old for name in graph.labels)
    print(
        "full guard",
        n,
        "face controls",
        len(ports),
        "wrapper plus test AND/OR/depth",
        graph.summary,
        "positives with two supporters",
        triangle.bit_count(),
    )


def catalogue():
    # Each of the six edges is an OR of two raw switches. Use
    # canonical signed catalogue indices for the entire substitution.
    edges = tuple(combinations(range(4), 2))
    g = Gates(12)
    edge = [g.join(g.var(2 * j), g.var(2 * j + 1)) for j in range(6)]
    terms = [[e for e, ends in enumerate(edges) if i not in ends] for i in range(4)]
    solver = Graph(g, g.any(g.all(edge[e] for e in term) for term in terms))
    v = 19
    palette = Permissions(v)
    fixed = {public(v, c) for c in [(13, 14, 17), (-17, 15, 16)]}
    for i, term in enumerate(terms):
        for e in term:
            fixed.add(public(v, (-13 - i, 1 + 2 * e, 2 + 2 * e)))
    positions = [
        [public(v, (-1 - j, a, b)) for a, b in product([18, -18], [19, -19])]
        for j in range(12)
    ]
    keys = set().union(*positions)
    assert len(keys) == 48 and len(fixed) == 14 and keys.isdisjoint(fixed)
    test = z3.Solver()
    test.add(palette.install(fixed))
    word = [z3.Bool(f"allow_{i}") for i in range(12)]
    for i, ks in enumerate(positions):
        test.add(*(z3.Or(word[i], clause) for clause in palette.install(ks)))
    tally = 0
    mask = (1 << 4096) - 1
    bits = [mask // ((1 << (1 << i)) + 1) << (1 << i) for i in range(12)]
    table = solver.eval({g.var(i): b for i, b in enumerate(bits)})
    labels = bits + [table[i] for i in solver.rows]
    true = table[solver.out]
    for row in range(1 << 12):
        model = test.check(
            *(x if (row >> i & 1) else z3.Not(x) for i, x in enumerate(word))
        )
        expected = any(all((row >> (2 * e)) & 3 for e in term) for term in terms)
        assert model == (z3.sat if expected else z3.unsat)
        assert expected == (true >> row & 1)
        tally += expected
    for c in product(range(2), repeat=4):
        coloured = sum(3 << (2 * i) for i, (a, b) in enumerate(edges) if c[a] != c[b])
        assert not true >> coloured & 1

    signed_cover(v, fixed, terms, bits, true, labels)
    pin = {2 * e for e in terms[3]}
    no = mask ^ true
    result = []
    for mode in range(3):
        pool = no
        if mode == 1:
            # The affine equation has to hold through the actual sample.
            x, y, z = sorted(pin)
            pool &= bits[x] ^ bits[y] ^ bits[z]
        if mode == 2:
            x, _, _ = sorted(pin)
            pool &= bits[x]
        result.append([survive(labels, pool, pin, w) for w in range(1, 4)])
    assert result == [
        [True, True, False],
        [True, False, False],
        [True, False, False],
    ], result
    print(
        "SAT permissions",
        8 * comb(v, 3),
        "solver AND/OR/depth",
        solver.summary,
        "accept",
        tally,
        "of 4096, paired",
        tally * tally,
        "of",
        4096**2,
        "stable for width 1 to 3",
        result,
    )


if __name__ == "__main__":
    ranks()
    mixed()
    catalogue()
