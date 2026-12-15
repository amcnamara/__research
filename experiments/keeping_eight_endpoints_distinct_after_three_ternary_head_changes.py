"""Test every disjoint placement and transfer the surviving exclusions."""

from itertools import combinations

import networkx as nx
from checking_one_three_and_five_ternary_patterns_on_the_same_links import (
    ALL,
    both,
    chart,
    combine,
    far,
    fixture,
    force,
    independent,
    legal,
    lines,
    marks,
    method,
    physical,
    score,
    shifts,
)


def all_distinct(k, s):
    n = 18 * k + 7
    P = fixture(n, marks(k, s))
    D = far(n)[5]
    H = chart(P)
    data = list(shifts(D, H))
    U = [x for l in lines(P, D, H, data) for x in l]
    head = {a: i for i, row in enumerate(P) for a in row[:2]}
    names = range(2 * n)
    choices = [(1 << (j // 2)) | (1 << head[j]) for j in names]
    count = calls = 0
    gaps = []
    bit = [[0] * 3 for j in names]

    def add(X):
        assert legal(P, D, X)
        i = sum(bit[0]) + 1
        for j in names:
            bit[j][X[j]] |= i

    for x in U:
        add(x)
    for g, h in combinations(names, 2):
        if choices[g] & choices[h]:
            continue
        rest = [i for i in names if not (choices[i] & (choices[g] | choices[h]))]
        R = None
        for e, r in combinations(rest, 2):
            if choices[e] & choices[r]:
                continue

            count += 1
            if R is None:

                def plus(U, V):
                    a, b, c = U
                    p, q, z = V
                    return [
                        (a & p) | (b & z) | (c & q),
                        (a & q) | (b & p) | (c & z),
                        (a & z) | (b & q) | (c & p),
                    ]

                gh = plus(bit[g], bit[h])
                R = {i: plus(gh, bit[i]) for i in rest}
            if not all(x & y for x in R[e] for y in R[r]):
                ans = combine(H, data, (e, r), g, h)
                calls += 1
                for X in ans.values():
                    assert legal(P, D, X)
                    add(X)
                R = None
                if len(ans) < 9:
                    gaps.append((g, h, e, r, ALL - ans.keys()))

    print(s, count, calls, len(gaps), sum(bit[0]).bit_length(), flush=True)

    assert count == 588540
    return gaps


def distinct(k):
    n = 18 * k + 7
    S = marks(k, 0)
    g, e, r = [2 * i + 3 for i in S]
    h = e - 2
    D = far(n)[5]
    U = (n, g, h, e, r, D, ALL - {(2, 1)})
    P = fixture(n, S)
    return U, P


def check(k):
    args, P = distinct(k)
    n, g, h, e, r, D, E = args
    H = chart(P)
    q = {j: i for i, row in enumerate(P) for j in row[:2]}
    assert len({x for j in (g, h, e, r) for x in (j // 2, q[j])}) == 8
    G = nx.Graph(
        [(({g: h, h: g}.get(j, j)) // 2, i) for i, row in enumerate(P) for j in row[:2]]
    )
    assert (
        G.size() == 2 * n
        and nx.number_of_selfloops(G) == 0
        and nx.edge_connectivity(G) == 4
    )
    data = list(shifts(D, H))
    assert combine(H, data, (e, r), g, h).keys() == E
    if k == 1:
        assert independent(P, D, e, r, g, h) == E
    for seed in (37, 38):
        C, (a, b) = physical(args, P, seed)
        for i, j in sorted(ALL):
            log = []
            W = both(C, (a[i], b[j]), log, backend=method)
            assert log and log[-1][1] == 8
            if (i, j) not in E:
                assert W is False
                continue
            assert W and not score(C, W)
            V = W | {len(W) + l: 0 for l in range(1, 5)}
            parent = force(C, a[i])
            assert [score(force(parent, B), V) for B in b] == [
                int(l != j) for l in range(3)
            ]
        print("eight", len(C), seed, a, b, a[2], b[1], flush=True)


if __name__ == "__main__":
    for s in range(3):
        gaps = all_distinct(1, s)
        print(gaps, flush=True)
        assert len(gaps) == 2 and all(len(z[-1]) == 1 for z in gaps)
        if s == 0:
            assert gaps == [(5, 21, 23, 39, {(2, 1)}), (7, 23, 5, 39, {(1, 2)})]
    for k in (1, 2, 5, 10):
        check(k)
