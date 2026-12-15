"""All two-dimensional images, actual histories and a third physical request."""

from itertools import combinations, product

import networkx as nx
from checking_all_projections_of_two_separate_ternary_pins import charges
from checking_one_three_and_five_ternary_patterns_on_the_same_links import (
    Field,
    Random,
    Selector,
    affine,
    both,
    calls,
    chart,
    combine,
    controls,
    crossed,
    far,
    fixture,
    force,
    joint,
    legal,
    marks,
    method,
    packet,
    printed_rows,
    probe,
    score,
    shifts,
    transformed,
)

ALL = set(product(range(3), repeat=3))
GAPS = (
    {(0, 2, 0), (2, 0, 0)},
    {(0, 1, 0), (2, 0, 0), (2, 1, 0), (2, 1, 2)},
    {(1, 2, 2)},
)


def ordinary(n, m):
    assert n >= 12 and not n % 3 and 4 <= m <= n - 7
    P = fixture(n, [])
    D = charges([0] * (n - 5) + [1] * 5)
    q = (2 * n - 7, 2 * n - 1, 2 * n - 9)
    return P, D, q, 1, 2 * m, ALL - GAPS[m % 3], None


def turned(k, repair=False):
    n = 18 * k + 7
    S = marks(k, 0)
    g, h = 2 * S[0] + 5, 2 * S[1] + 3
    q = 2 * S[0] + 3, 2 * S[2] + 5, 2 * S[2] + 7
    S[1] -= int(repair)
    return (
        fixture(n, S),
        far(n)[5],
        q,
        g,
        h,
        ALL if repair else ALL - {(1, 0, 0)},
        method,
    )


def physical64(P, D, q, g, h, seed):
    A = [j for R in P for j in R[:2]]
    d = D.copy()
    d[g], d[h] = D[h], D[g]
    T = affine(crossed(A, g, h), (g, h), d)
    C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    return C, tuple(
        [K[9 * u + 3 * ((x + 2 * (u % 2)) % 3) + 1] for x in range(3)] for u in q
    )


def rank_two(E):
    # One test for each possible kernel of a rank two projection.
    directions = [d for d in sorted(ALL) if next((a for a in d if a), 0) == 1]
    assert len(directions) == 13
    for d in directions:
        assert {
            tuple((x + i * v) % 3 for x, v in zip(z, d)) for i in range(3) for z in E
        } == ALL


def check(case):
    P, D, q, g, h, E, backend = case
    n = len(P)
    head = {v: i for i, row in enumerate(P) for v in row[:2]}
    assert len({x for e in (*q, g, h) for x in (head[e], e // 2)}) == 10
    if h != 8 or backend:
        G = nx.Graph((({g: h, h: g}.get(v, v)) // 2, head[v]) for v in head)
        assert G.size() == 2 * n and not nx.number_of_selfloops(G)
        if n < 100:
            assert nx.edge_connectivity(G) == 4
    if backend is None:
        X = joint([(2 * i, 2 * i + 1) for i in range(n)], D, q, g, h)
    else:
        H = chart(P)
        X = combine(H, list(shifts(D, H)), q, g, h)
    assert X.keys() == E and len(E) > 9
    for z, Y in X.items():
        assert legal(P, D, Y)
        assert z == tuple((Y[i] + Y[g] + Y[h]) % 3 for i in q)
    rank_two(E)


def by_flux(m, t):
    """Admissible triples at fixed flux on the ordinary chart."""
    A = 2 * m + 1
    if t == 0:
        return {(x, y, z) for x, y, z in ALL if x == y or z == (x - 1) % 3}
    if t == 2:
        return {(2 * A % 3, 2 * A % 3, 2 * (A + 1) % 3)}
    pairs = {(A % 3, (A + 1) % 3), ((A - 1) % 3, (A + 1) % 3), (-A % 3, 1)}
    pairs.update((y, (m + 1 - y) % 3) for y in range(3))
    pairs.update(((m + 1) % 3, z) for z in range(3))
    return {(x, y, z) for y, z in pairs for x in range(3)}


def independent(case):
    # Direct table on the positive chart, keeping assignments on the cut.
    P, D, q, g, h, E, backend = case
    boundary = []
    keep = {((), (0, 0, 0, 0))}
    for row in P:
        after = sorted(set(row) ^ set(boundary))
        a, b, c, d = row
        local = {}
        for x, y, z in product(range(3), repeat=3):
            Y = {a: x, b: y, c: z, d: (x + D[a] + y + D[b] - z) % 3}
            if Y.get(g, 0) or not legal([row], D, Y):
                continue
            t = (
                sum(Y[s] for s in (0, 1, 2 * len(P) - 1) if s in (c, d)) % 3
                if backend is None
                else 0
            )
            v = (t,) + tuple(sum(Y[s] for s in (i, g, h) if s in (c, d)) % 3 for i in q)
            local.setdefault(tuple(Y[t] for t in boundary if t in row), []).append(
                (Y, v)
            )
        nxt = set()
        for front, acc in keep:
            X = dict(zip(boundary, front))
            for Y, v in local.get(tuple(X[t] for t in boundary if t in row), ()):
                Z = X | Y
                nxt.add(
                    (
                        tuple(Z[t] for t in after),
                        tuple((i + j) % 3 for i, j in zip(v, acc)),
                    )
                )
        keep, boundary = nxt, after
    assert {z[1:] for a, z in keep} == E
    if backend is None:
        for t in range(3):
            assert {z[1:] for _, z in keep if z[0] == t} == by_flux(h // 2, t)


def signs(case, seed, markers):
    P, D, q, g, h, E, backend = case
    C, p = physical64(P, D, q, g, h, seed)
    assert len(C) == 90 * len(P)
    # Keep the literal choices fixed while varying the third trit.
    if len(P) <= 25:
        for I, J in combinations(p, 2):
            for a, b in product(I, J):
                W = both(C, (a, b), backend=backend)
                assert W and not score(C, W)
    for x, y, z in sorted(ALL):
        a, b, c = p[0][x], p[1][y], p[2][z]
        log = []
        W = both(C, (a, b, c), log, backend=backend)
        assert log and log[-1][1] == len(E), log
        if (x, y, z) not in E:
            assert W is False
            continue
        assert W and not score(C, W)
        V = W | {len(W) + i: 0 for i in range(1, 7)}
        parent = force(force(C, a), b)
        assert [score(force(parent, v), V) for v in p[2]] == [
            int(i != z) for i in range(3)
        ]
        if len(P) == 12 and (x, y, z) == (2, 1, 1):
            A = Selector(V, force(parent, c), seed - 37)
            j = 2 * len(V)
            assert A.variables[j : j + 2] == bytes((38 - seed, seed - 37))
            probe(Field(A.Q), A)
            markers.append(A.variables[j + 1])
    print("signed", len(C), seed, q, g, h, len(E), p, flush=True)
    return p


def main():
    markers = []
    count = 0
    for n in range(12, 43, 3):
        for m in range(4, n - 6):
            case = ordinary(n, m)
            check(case)
            if n <= 15:
                independent(case)
            count += 1
    print("ordinary", count)
    for k in range(1, 9):
        for repair in (False, True):
            case = turned(k, repair)
            check(case)
            if k == 1:
                independent(case)
    print("distant", 16, flush=True)
    for seed in (37, 38):
        signs(ordinary(12, 4), seed, markers)
        for n, first in ((15, 6), (60, 30)):
            prev = None
            for m in range(first, first + 3):
                p = signs(ordinary(n, m), seed, markers)
                assert prev is None or p == prev
                prev = p
        for k in (1, 3):
            assert signs(turned(k), seed, markers) == signs(
                turned(k, True), seed, markers
            )
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    main()
