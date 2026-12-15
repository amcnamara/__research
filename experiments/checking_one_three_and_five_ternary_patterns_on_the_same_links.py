"""Check the joint table before and after changing the same three destinations."""

from itertools import product
from random import Random

import networkx as nx
from checking_all_projections_of_two_separate_ternary_pins import (
    ALL,
    Field,
    Selector,
    affine,
    both,
    calls,
    controls,
    crossed,
    far,
    force,
    joint,
    manifest,
    packet,
    pins,
    printed_rows,
    probe,
    score,
    transformed,
)
from choosing_two_colours_on_permuted_short_ternary_links import (
    combine,
    legal,
    marks,
    method,
    plan,
    shared,
)
from reading_a_ternary_arc_without_a_common_centre import read
from varying_one_affine_reading_after_permuting_distant_heads import (
    chart,
    lines,
    shifts,
    solve,
)


def fixture(n, S):
    A = manifest(n)[0]
    B = A[:]
    for i, j in zip(S, S[1:] + S[:1]):
        x = 2 * ((i + 2) % n)
        y = 2 * ((j + 2) % n)
        B[y : y + 2] = A[x : x + 2]
    return [(B[2 * i], B[2 * i + 1], 2 * i, 2 * i + 1) for i in range(n)]


def physical(args, P, seed):
    _, g, h, e, r, D, _ = args
    A = [j for R in P for j in R[:2]]
    d = D.copy()
    d[g], d[h] = D[h], D[g]
    T = affine(crossed(A, g, h), (g, h), d)
    C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    return C, tuple(
        [K[9 * u + 3 * ((x + 2 * (u % 2)) % 3) + 1] for x in range(3)] for u in (e, r)
    )


def project(U, e, r, g, h):
    return tuple((U[j] + U[g] + U[h]) % 3 for j in (e, r))


def independent(P, D, e, r, g, h):
    # All legal assignments modulo translation, accumulated in original cell order.
    keep = {((), 0, 0)}
    bd = []
    for row in P:
        after = sorted(set(row) ^ set(bd))
        m = [(e, g, h).count(j) for j in row[2:]]
        q = [(r, g, h).count(j) for j in row[2:]]
        pairs = {}
        for x, y, z in product(range(3), repeat=3):
            a, b, c, d = row
            t = (x + D[a] + y + D[b] - z) % 3
            U = {a: x, b: y, c: z, d: t}
            if U.get(g, 0) or not legal([row], D, U):
                continue
            pairs.setdefault(tuple(U[j] for j in bd if j in row), []).append(
                (U, m[0] * z + m[1] * t, q[0] * z + q[1] * t)
            )
        nxt = set()
        for state, u, v in keep:
            X = dict(zip(bd, state))
            for U, dx, dy in pairs.get(tuple(X[j] for j in bd if j in row), ()):
                Y = X | U
                nxt.add((tuple(Y[j] for j in after), (u + dx) % 3, (v + dy) % 3))
        bd, keep = after, nxt
    return {(a, b) for _, a, b in keep}


def random_comparison():
    rng = Random(1810)
    for j in range(48):
        n = 21 + j % 6
        i = rng.randrange(n)
        P = fixture(n, [i, (i + 7) % n, (i + 14) % n])
        D = {x: rng.randrange(3) for x in range(2 * n)}
        D[0] = (D[0] - sum(D.values())) % 3
        e, r, g, h = rng.sample(range(2 * n), 4)
        H = chart(P)
        E = independent(P, D, e, r, g, h)
        for rev in (False, True):
            B, d = (
                (P, D)
                if not rev
                else (
                    [(c, z, a, b) for a, b, c, z in P],
                    {i: -v % 3 for i, v in D.items()},
                )
            )
            out = method(B, d, (e, r), g, h, [])
            U = {
                tuple((x - (D[u] + D[g] + D[h]) * rev) % 3 for x, u in zip(y, (e, r)))
                for y in out
            }
            assert U == E
        assert H
    print("independent", 48 * 2)


def check(k, s):
    n = 18 * k + 7
    args = far(n)
    _, g, h, e, r, D, _ = args
    P = fixture(n, marks(k, s))
    G = nx.Graph([(j // 2, i) for i, row in enumerate(P) for j in row[:2]])
    assert G.size() == 2 * n and not nx.number_of_selfloops(G)
    if n < 125:
        assert nx.edge_connectivity(G) == 4
    H = chart(P)
    data = list(shifts(D, H))
    L = list(plan(k, s))
    assert len(L) == [3, 5, 1][s]
    for t in L:
        for w, X in t.items():
            assert legal(P, D, X) and project(X, e, r, g, h) == w
        for a, b, c, d in P:
            assert all((X[a] + D[a] - X[b] - D[b]) % 3 == 0 for X in t.values()) or all(
                X[c] == X[d] for X in t.values()
            )
        for v, Y in t.items():
            for u, X in t.items():
                w = tuple((-a - b) % 3 for a, b in zip(v, u))
                assert w in t and all((t[w][j] + Y[j] + X[j]) % 3 == 0 for j in X)
    exact = combine(H, data, (e, r), g, h)
    E = (ALL - {(0, 1), (1, 1)}) if not s else ALL
    assert {w for t in L for w in t} == exact.keys() == E
    assert all(legal(P, D, X) and project(X, e, r, g, h) == w for w, X in exact.items())
    if k == 1:
        assert independent(P, D, e, r, g, h) == E
    found = {project(U, e, r, g, h) for t in lines(P, D, H, data) for U in t}
    assert found <= E
    for a, b in ((1, 0), (0, 1), (1, 1), (1, 2)):
        assert {(a * x + b * y) % 3 for x, y in found} == {0, 1, 2}
    print(
        "placement", k, s, len(E), len(L), "line union", sorted(E - found), flush=True
    )
    return args, P, E


def actual():
    markers = []
    for k in (1, 2, 5, 10):
        n = 18 * k + 7
        old = far(n)
        n, g, h, e, r, D, U = old
        assert (
            joint([(2 * i, 2 * i + 1) for i in range(n)], D, (e, r), g, h).keys() == U
        )
        for s in (0, 1, 2):
            args, P, E = check(k, s)
            for seed in (37, 38):
                C, (a, b) = physical(args, P, seed)
                assert len(C) == 90 * n
                assert (a, b) == pins(n, g, h, e, r, D, seed)[1]
                if k == 1:
                    for key in a + b:
                        W = read(C, key, backend=solve)
                        assert W and not score(C, W)
                for i, j in sorted(ALL):
                    log = []
                    W = both(C, (a[i], b[j]), log, backend=shared)
                    if (i, j) == (0, 1):
                        alt = both(C, (a[i], b[j]), backend=method)
                        assert (alt is False) == (W is False) and alt is not None
                    assert ("patterns", s, [3, 5, 1][s]) in log and log[-1][1] == len(
                        E
                    ), log
                    if (i, j) not in E:
                        assert W is False
                        continue
                    assert W and not score(C, W)
                    V = W | {len(W) + l: 0 for l in range(1, 5)}
                    parent = force(C, a[i])
                    assert [score(force(parent, B), V) for B in b] == [
                        int(l != j) for l in range(3)
                    ]
                    if (k, s, i, j) == (1, 1, 0, 1):
                        Q = Selector(V, force(parent, b[j]), seed - 37)
                        u = 2 * len(V)
                        assert Q.variables[u : u + 2] == bytes((38 - seed, seed - 37))
                        probe(Field(Q.Q), Q)
                        markers.append(Q.variables[u + 1])
                print("signed", len(C), seed, a, b, len(E), log[0], log[2], flush=True)
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    random_comparison()
    actual()
