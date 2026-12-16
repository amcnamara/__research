"""Exercise the projection of the *whole* SAT cube into linear clauses.

All inputs and outputs are sets of zero permission indices. Print the
complement sparsely. The same two pads are used across every variable.
The finite core checks the literal substitutions, not a degree asymptotic.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt
from random import Random

import checking_the_unsatisfiable_inputs_available_to_the_monotone_choice as old
import z3
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public


def core():
    # Stop at the first unsatisfiable prefix. No minimization needed.
    F = old.code()
    l, r = 0, len(F)
    assert old.model(F) is None
    while l + 1 < r:
        mid = (l + r) // 2
        if old.model(F[:mid]) is None:
            r = mid
        else:
            l = mid
    G = F[:l]
    assert old.model(G) is not None and old.model(F[:r]) is None
    p, q, s = F[l]
    u, v, a, b = 32, 33, 34, 35
    H = G + [(p, q, -u), (u, s, -a), (q, s, -v), (v, p, -b)]
    Z = {public(35, C) for C in H}
    old.linear(35, Z, True)
    # Both signs of each pad tested independently, on the actual print.
    D = Permissions(35)
    S = z3.Solver()
    S.add(D.install(Z))
    assert S.check() == z3.sat
    for bit in [u, v, a, b]:
        assert S.check(D.form[bit]) == z3.unsat
    # With both triggers true a formal restriction leaves the
    # old clause or a complementary pair, before Boolean reduction.
    subst = {u: -s, v: -p, a: True, b: True}

    def project(C):
        for t in C:
            h = subst.get(abs(t), abs(t))
            if h is True:
                assert t < 0
            else:
                yield h if t > 0 else -h

    actual = Counter(frozenset(project(C)) for C in old.clauses(35, Z))
    assert actual == Counter(map(frozenset, F[:r] + [F[l], (s, -s), (p, -p)]))
    print("core", r, F[l], len(H))
    return H, u, a, b


def setup(v, g):
    # g! = O(v^(1/4)) for the asymptotic default. Small explicit
    # group counts in the tests also exercise the three cases.
    if g is None:
        g = 3
        while factorial(g + 1) ** 4 <= v:
            g += 1
    D = factorial(g - 1)
    m = 1 + (isqrt(2 * v - 1) + D - 1) // D * D
    assert m * m >= 2 * v and all(gcd(m, j) == 1 for j in range(1, g))
    h = (v + g - 1) // g
    b = (h + m - 1) // m
    tags = 2 * (b + (m - 1).bit_length())
    sub = isqrt(6 * max(0, h - 2)) + 1
    return g, m, b, tags, sub


def choices(v, g=None):
    g, m, b, tags, sub = setup(v, g)
    width = m + tags + sub
    used = set()
    for scope in combinations(range(v), 3):
        for last in range(2):
            kind = len({x % g for x in scope})
            if kind == 3:
                A, B = divmod(2 * (sum(scope) % v) + last, m)
                out = tuple((A + B * (x % g)) % m for x in scope)
            elif kind == 2:
                third = next(
                    x for x in scope if sum(x % g == y % g for y in scope) == 1
                )
                r, s = sorted(x for x in scope if x != third)
                br, ar = divmod(r // g, m)
                bs, asite = divmod(s // g, m)
                if br != bs:
                    tag = (br + bs) % b
                else:
                    tag = b + (ar ^ asite).bit_length() - 1
                A, B = divmod(2 * third + last, m)
                bank = {r: (A + asite) % m, s: (B + ar) % m, third: m + 2 * tag + last}
                out = tuple(bank[x] for x in scope)
            else:
                for guess in product(range(sub), repeat=3):
                    pairs = list(combinations(zip(scope, guess, strict=True), 2))
                    if used.isdisjoint(pairs):
                        used.update(pairs)
                        out = tuple(m + tags + y for y in guess)
                        break
                else:
                    raise AssertionError("no lift")
            for x, y in product(range(2), repeat=2):
                bands = (x, y, x ^ y)
                sig = (x, y, last)
                row = tuple(
                    (1 if t else -1) * (1 + i) for i, t in zip(scope, sig, strict=True)
                )
                target = tuple(
                    (1 if t else -1) * (36 + 2 * width * i + band * width + k)
                    for i, k, band, t in zip(scope, out, bands, sig, strict=True)
                )
                yield row, target, kind


def packing(H, a, b, v, g=None):
    params = setup(v, g)
    width = sum(params[i] for i in [1, 3, 4])
    w = 35 + 2 * v * width
    fixed = {public(w, C) for C in H}
    for i in range(v):
        for j in range(2 * width):
            p = 36 + 2 * width * i
            C = (-p - j, p + (j + 1) % (2 * width), a if j % 2 == 0 else b)
            fixed.add(public(w, C))
    assert len(fixed) == len(H) + w - 35
    lift = {}
    stats = Counter()
    for R, C, kind in choices(v, g):
        stats[kind] += 1
        k, t = public(v, R), public(w, C)
        assert k not in lift
        lift[k] = t
        # Recover all old sites and signs after enforcing equality.
        image = tuple(
            (1 if l > 0 else -1) * (1 + (abs(l) - 36) // (2 * width)) for l in C
        )
        assert R == image
        # On the hard restriction the same concrete assignment works for
        # every moving clause, including all eight signs simultaneously.
        assert sum(((abs(l) - 36) // width) % 2 == (l > 0) for l in C) >= 2
    bottom = fixed | set(lift.values())
    assert len(lift) == 8 * comb(v, 3) and len(bottom) == len(fixed) + len(lift)
    old.linear(w, bottom, v == 3)
    print("packing", v, params, w, 8 * comb(w, 3), len(fixed), sorted(stats.items()))
    return w, fixed, lift


def test_cube(H, a, b):
    w, fixed, lift = packing(H, a, b, 3, 3)
    D = Permissions(w)
    S = z3.Solver()
    S.add(D.install(fixed))
    for z in range(256):
        Z = {lift[i] for i in range(8) if (z >> i) & 1}
        assert S.check(*D.install(Z)) == (z3.unsat if z == 255 else z3.sat)
    print("entire smallest cube", 256)
    # Dropping the extra sign on the outside site loses a pair.
    bad = [T for R, T, _ in choices(8, 3) if R in {(-1, -2, -4), (-1, -2, 4)}]
    (u, t, _), (v, r, _) = bad
    assert u == v and abs(r) == abs(t) + 1
    print("outside tag needs the last bit", bad)
    for v, g in [(8, 3), (18, 4), (24, 3)]:
        packing(H, a, b, v, g)


def test_rank(H, a, b):
    rank = old.rank
    v = rank.V
    w, fixed, lift = packing(H, a, b, v)
    perm = Permissions(w)
    S = z3.Solver()
    S.add(perm.install(fixed | {lift[i] for i in rank.base()}))
    rng = Random(16122026)
    cols = [1 + 2 * rng.randrange(1 << (rank.R - 1)) for _ in range(rank.N)]
    W = [r for _, r in rank.release(cols)]
    D = {}
    for u in W[0]:
        D.setdefault((u.bit_count(), rank.predicate(u)), u)
    counts = Counter()
    for x, y, z in product(D.values(), repeat=3):
        T = W[0][x] | W[1][y] | W[2][z]
        want = rank.predicate(x) and (rank.predicate(y) or rank.predicate(z))
        Z = {lift[i] for i in T}
        assert S.check(*perm.install(Z)) == (z3.sat if want else z3.unsat)
        counts[want] += 1
    print("same rank cube, entire cube passes the cover", counts)


def graph(H, u, a, b, q):
    t = q + 1
    L, G, coords, _, _ = old.template(q)
    w = 35 + t + 3 * L
    p = tuple(range(36, 36 + t))
    fixed = {public(w, C) for C in H}
    for i in range(t):
        fixed.add(
            public(w, (-p[i], p[i + 1] if i + 1 < t else u, b if (t - i) % 2 else a))
        )
    changes = []
    for block in range(3):
        off = 35 + t + block * L
        for row in G[: t * (q - 2)]:
            fixed.add(public(w, tuple(x + off if x > 0 else x - off for x in row)))
        E = {}
        for i, j in combinations(range(t), 2):
            E[i, j] = {
                public(w, (-coords[i][c] - off, -coords[j][c] - off, p[(i + j) % t]))
                for c in range(q)
            }
        assert all(len(row) == q for row in E.values())
        # Keep a colouring at each block, with two edge permissions
        # whose joint loss is fatal there.
        for edge in list(E)[2:]:
            fixed.update(E[edge])
        changes.append(E[0, 1] | E[0, 2])
    bottom = fixed | set.union(*changes)
    assert len(bottom) == len(H) + t + 3 * (t * (q - 2) + q * comb(t, 2))
    old.linear(w, bottom, True)
    D = Permissions(w)
    D.check(fixed, True)
    trials = []
    for mask in range(1, 8):
        N = fixed | set().union(*(d for i, d in enumerate(changes) if mask >> i & 1))
        D.check(N, False)
        trials.append(N)
    # Every gate of the dual XOR chain computes some affine form on
    # the three switch bits or a function of the two child forms. Tag
    # each live intermediate by all supporting rows among the seven.
    parity = 0
    supports = Counter()
    for j in sorted(set.union(*changes)):
        A = sum(1 << i for i, d in enumerate(changes) if j in d)
        for f, g in product((0, 1), repeat=2):
            values = [
                (
                    f ^ ((parity & i).bit_count() & 1),
                    g ^ int(j in (trials[i - 1] if i else fixed)),
                )
                for i in range(8)
            ]
            if all(values[0]):
                size = sum(all(vals) for vals in values[1:])
                assert size > 0
                supports[size] += 1
        parity ^= A
    assert parity == 0
    print("linear colour", q, w, 8 * comb(w, 3), len(bottom), len(trials), supports)


if __name__ == "__main__":
    H, u, a, b = core()
    test_cube(H, a, b)
    test_rank(H, a, b)
    for q in range(3, 7):
        graph(H, u, a, b, q)
