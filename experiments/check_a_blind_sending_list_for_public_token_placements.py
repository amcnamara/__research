"""Blind first-side lists on the extracted placement problem at one site pattern."""

from collections import Counter
from itertools import combinations
from math import isqrt
from random import Random

from permutation_loads_for_interacting_public_token_lists import balanced, bound


def moments(p):
    one = list(enumerate(p))
    return [(0,)] + one + [(i, x, j, y) for (i, x), (j, y) in combinations(one, 2)]


def compress(k):
    """Finite Fisher--Yates compression check. Keep exact rational weights."""
    import sympy as sp

    A = {tuple(range(k)): sp.Integer(1)}
    for r in range(2, k + 1):
        vals = Counter()
        for p, w in A.items():
            for a in range(r):
                q = list(p)
                q[a], q[r - 1] = q[r - 1], q[a]
                vals[tuple(q)] += w / r
        cases = list(vals)
        pts = [set(moments(p)) for p in cases]
        rows = sorted(set.union(*pts))
        matrix = sp.Matrix([[int(key in v) for v in pts] for key in rows])
        mass = sp.Matrix(list(vals.values()))
        before = matrix * mass
        while True:
            basis = matrix.nullspace()
            if not basis:
                break
            d = basis[0]
            step = min(a / b for a, b in zip(mass, d) if b > 0)
            mass -= step * d
            live = [i for i, v in enumerate(mass) if v]
            cases = [cases[i] for i in live]
            matrix = matrix[:, live]
            mass = mass[live, :]
        assert matrix * mass == before and all(w > 0 for w in mass)
        A = dict(zip(cases, mass))
    assert sum(A.values()) == 1
    score = Counter()
    for p, w in A.items():
        for t in moments(p):
            score[t] += w
    for i, j in combinations(range(k), 2):
        for x in range(k):
            assert score[i, x] * k == 1
            for y in range(k):
                assert score[i, x, j, y] * k * (k - 1) == int(x != y)
    print("Exact menu", k, len(A))


def hostile(k, disjoint):
    tx = list(range(k))
    rx = list(range(k, 2 * k))
    sites = set(range(2 * k + 13))
    X, Y = set(tx), set(rx)
    dom = {i: sites - {i % k, k + i % k} for i in tx + rx}
    if disjoint:
        menu = [[(i + c) % k for i in tx] for c in range(1, k)]
    else:
        menu = []
        rng = Random(487201)
        for _ in range(k - isqrt(k - 1) - 7):
            while True:
                a = rng.sample(tx, k)
                if all(i != x for i, x in enumerate(a)):
                    break
            menu.append(a)
        assert max(Counter((i, x) for p in menu for i, x in enumerate(p)).values()) > 1
    # c goes from one through k-1, distinct even for overlapping lists.
    edges = set()
    for c, p in enumerate(menu, 1):
        y = k + c
        for j in rx:
            if y in dom[j]:
                i = (j - c) % k
                edges.add((i, p[i], j, y))
    for c, p in enumerate(menu, 1):
        assert all(x in dom[i] for i, x in enumerate(p))
        y = k + c
        assert {j for j in rx if y in dom[j]} == {j for i, x, j, z in edges if p[i] == x and z == y}
    cert = bound(k, dom, edges)
    assert cert[0] >= 0
    if disjoint:
        # The general bound pays for one target first. The remaining
        # targets cost one more. The exact row loss is only one.
        assert cert[1] == 2
        for j in rx:
            assert {x for i, x, t, y in edges if t == j} == {j - k}
            assert max(Counter(i for i, x, t, y in edges if t == j).values()) == 1
    dest, trace = balanced(k, tx, X, rx, Y, edges, dom, cert)
    assert set(dest.values()) == X | Y and len(dest) == 2 * k
    assert all(x in dom[t] for t, x in dest.items())
    assert all(dest[i] != x or dest[j] != y for i, x, j, y in edges)
    print("Killed", len(menu), len(edges), cert, trace)


if __name__ == "__main__":
    compress(4)
    compress(5)
    hostile(45, False)
    hostile(45, True)
