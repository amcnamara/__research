"""Parity maxima and signed affine choices on the two existing graph laws.

Complete small probability tables use independent labels, then optional
coin deletions. The SAT check uses every permission of a 14-vertex graph
instance. It includes the active edge of a negative proof in the actual
binary implementation. No independence across *all* edges is assumed.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb

from reading_a_sat_word_from_a_short_negative_support import Gates
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public
from two_minimum_circuits_with_opposite_costs_for_choosing_supported_signals import (
    table,
    trial,
)


def parity(q):
    pairs = list(combinations(range(q + 1), 2))
    N = 1 << len(pairs)
    base = [0] * N
    for col in product(range(q), repeat=q + 1):
        mask = sum(1 << i for i, (u, v) in enumerate(pairs) if col[u] == col[v])
        base[mask] += 1
    assert base[0] == 0 and sum(base) == q ** (q + 1)
    coins = base.copy()
    for j in range(len(pairs)):
        bit = 1 << j
        for i in range(N):
            if i & bit:
                continue
            # Missing stays missing. Present disappears with probability 1/q.
            coins[i | bit] = q * coins[i | bit] + coins[i]
            coins[i] *= q - 1
    assert coins[0] == 0 and sum(coins) == q ** (q + 1 + len(pairs))
    for i, law in enumerate([base, coins]):
        n = sum(law)
        vals = law.copy()
        for j in range(len(pairs)):
            bit = 1 << j
            for x in range(N):
                if not x & bit:
                    u, v = vals[x], vals[x | bit]
                    vals[x] = u + v
                    vals[x | bit] = u - v
        assert vals[0] == n
        best = vals.index(min(vals))
        mass = Fraction(n - min(vals), 2 * n)
        assert mass == Fraction(
            sum(w for x, w in enumerate(law) if (x & best).bit_count() % 2), n
        )
        print("colours, thin, parity, peak", q, i, hex(best), mass, float(mass))
        if q == 3 and not i:
            assert mass >= Fraction(7, 9)
        if q == 4:
            p = Fraction(3, 4) ** 2
            assert mass == (Fraction(37, 64) if i else Fraction(3, 4))
            assert mass > p
            print("matching contrast", p, mass > p)


def coordinates():
    q = 4
    t = 14
    v = t * 5 + 6
    n = 8 * comb(v, 3)

    def bit(i, j):
        return 5 * i + j + 1

    fixed = []
    edge = {}
    for i in range(t):
        a, b, c, d, u = (bit(i, j) for j in range(5))
        fixed.append({public(v, T) for T in [(a, b, u), (-u, c, d)]})
    for i, j in combinations(range(t), 2):
        edge[i, j] = [
            public(v, (-bit(i, w), -bit(j, w), s * bit(i, (w + 1) % q)))
            for w in range(q)
            for s in [-1, 1]
        ]
    all_used = set().union(*fixed, *edge.values())
    assert len(all_used) == 2 * t + 2 * q * comb(t, 2)

    def clique(start):
        verts = range(start, start + q + 1)
        return set().union(
            *(fixed[i] for i in verts), *(edge[e] for e in combinations(verts, 2))
        )

    R, S = clique(0), clique(5)
    match = [(10, 11), (12, 13)]
    reserve = [
        {
            public(v, tuple(sign[j] * (i + j) for j in range(3)))
            for sign in product((-1, 1), repeat=3)
        }
        for i in [v - 5, v - 2]
    ]
    assert not (reserve[0] | reserve[1]) & all_used

    def required(edges):
        return set().union(*fixed, *(edge[e] for e in edges))

    A = Permissions(v)
    A.check(R, False)
    A.check(S, False)
    # The zero S-coordinate forces all matching coordinates to zero
    # on any condition that can use the unprimed active branch.
    bad = required(set(combinations(range(5, 10), 2)))
    A.check(bad, False)
    inputs = [bad, bad | {j for e in match for j in edge[e]}]
    for state in range(4):
        col = [(i * i + 3 * i + 1) % 4 for i in range(t)]
        for i, (a, b) in enumerate(match):
            col[b] = (col[a] + ((state >> i) & 1)) % 4
        G = {e for e in edge if col[e[0]] != col[e[1]]}
        for thin in [False, True]:
            Y = required({e for e in G if not thin or e in match or sum(e) % 5})
            A.check(Y, True)
            inputs.append(Y)
    for Y in inputs[2:]:
        for T in reserve:
            A.check(Y | T, False)
    return n, R, S, [edge[e][0] for e in match], reserve, inputs


def verify(n, R, S, E, reserve, inputs, primed):
    D = Gates(n)
    A = D.any(D.X[j] for j in sorted(R))
    B = D.any(D.X[j] for j in sorted(S))
    L = D.any(D.X[j] for j in E)
    neg = D.all(D.X[j] ^ 1 for j in E)
    if primed:
        local = D.both(D.either(L, A), D.either(neg, B))
    else:
        local = D.either(D.both(neg, A), D.both(L, B))
    other = R | S | set(E)
    W = D.any(D.X[j] for j in range(n) if j not in other)
    g = D.both(local, W)
    assert len(D.left) == n + len(E) - 1
    names = D.reachable(g)
    assert sum(names[D.offset :]) == len(D.left)
    assert sum(names[: D.offset]) == n + len(E)
    U = (1 << len(inputs)) - 1
    raw = [U] * n
    for i, Y in enumerate(inputs):
        for j in Y:
            raw[j] ^= 1 << i
    F = table(D, raw, len(inputs))
    assert F[g] == U - 1 and F[A] == U and F[B] == U - 3
    V = trial(D, g, U, F, None)
    assert V == (U - 3 if primed else (U - 3) & F[L])
    # Holding the negative E leaves is enough when all matched edges
    # are present. Otherwise skip those names.
    active = F[neg] & (U - 3)
    if not primed:
        # This H uses the exact raw pins of the matching, which hold
        # on both an actual positive and an actual negative. Taking
        # those literals alone suffices, without holding any internal name.
        for j in E:
            assert not raw[j] & active
        # Give the trial only the required holds, suppressing
        # every semantic improvement at any other name.
        holds = [0] * len(F)
        for j in E:
            holds[D.X[j] ^ 1] = U
        for j, source in enumerate(D.X):
            holds[source] = F[source]
        V = trial(D, g, U, holds, U)
        assert V & active == active and active
    # On the active positive, select the first W leaf that survives
    # both actual deletions. Verify each visited gate in the original
    # representation, including all the gates of the long W prefix.
    t = (active & -active).bit_length() - 1
    ys = [inputs[t], *(inputs[t] | X for X in reserve)]
    raw = [7] * n
    for i, Y in enumerate(ys):
        for j in Y:
            raw[j] ^= 1 << i
    G = table(D, raw, 3)
    assert G[g] == 7
    chosen = bytearray(len(G))
    chosen[g] = 1
    for i in range(len(G) - 1, D.offset - 1, -1):
        if chosen[i]:
            assert G[i] == 7
            j, op = divmod(i - D.offset, 2)
            a, b = D.left[j] ^ op, D.right[j] ^ op
            if op:
                chosen[a if G[a] == 7 else b] = 1
            else:
                chosen[a] = chosen[b] = 1
    assert all(not m or x == 7 for m, x in zip(chosen, G, strict=True))
    print(
        "signed n gates matched primed active proof",
        n,
        len(D.left),
        len(E),
        primed,
        active.bit_count(),
        sum(chosen),
    )


if __name__ == "__main__":
    for q in [3, 4, 5]:
        parity(q)
    n, R, S, E, reserve, inputs = coordinates()
    for m, first in product([1, 2], [False, True]):
        verify(n, R, S, E[:m], reserve, inputs, first)
