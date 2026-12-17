"""Negative checks on the graph case of the common-image inference.

The candidate polars must SPAN the whole indicated edge space.
No search for an edge basis or for an old word is used.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

import pricing_a_genuine_address_by_public_quadratic_derivatives as raw
from comparing_all_graded_rows_of_the_old_measurement_test import Cube
from testing_all_quadratic_consequences_at_the_wrong_power_address import encode


def row(c, f):
    p = c.linear(f.lin, f.const)
    for i, r in enumerate(f.rows):
        for j in raw.support(r):
            p ^= c.mul(c.mul(1, i), j)
    return p


def remainder(v, W):
    while v and v.bit_length() - 1 in W:
        v ^= W[v.bit_length() - 1]
    return v


def verify(fs, item, R, stats):
    n = fs[0].n
    c = Cube(n, 3)
    W = c.close(row(c, f) for f in fs)
    r = len(item[3])
    if r > R:
        assert 0 in W
        stats["excess"] += 1
    elif r == R:
        ded = raw.forced(fs, item)
        assert all(not remainder(c.linear(a, b), W) for a, b in ded)
        stats["saturation"] += 1
        stats["reported equations"] += len(ded)
        stats["nonempty"] += bool(ded)
    else:
        stats["deficient"] += 1


def forms(n, E):
    out = []
    for i, j in E:
        a = [0] * n
        a[i] = 1 << j
        out.append(raw.Form(a))
    return out


def units(n, E):
    N = [set() for _ in range(n)]
    for i, j in E:
        N[i].add(j)
        N[j].add(i)
    allowed = set()
    bad = False
    for i, j in product(range(n), repeat=2):
        if all(x == y or y in N[x] for x in N[i] for y in N[j]):
            allowed.add(n * i + j)
            bad |= bool(N[i] & N[j])
    return allowed, bad


def all_graphs():
    stats = Counter()
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        for choice in range(1, 1 << len(edges)):
            E = [edges[i] for i in raw.support(choice)]
            fs = forms(n, E)
            observed = raw.relations(fs, raw.exterior_basis(fs))
            predicted, fail = units(n, E)
            assert len(observed) == len(predicted)
            assert all(set(raw.support(v)) <= predicted for v in observed)
            stats["unit spaces"] += 1
            try:
                raw.budget(fs)
            except ValueError as e:
                assert fail and str(e) == "inconsistent affine derivatives"
                stats["no shift"] += 1
                continue
            assert not fail
            R = len(raw.span([(1 << i) ^ (1 << j) for i, j in E]))
            # Vary every right side, even on contradictory data.
            if n <= 4:
                for w in range(1 << len(E)):
                    H = [raw.Form(f.rows, 0, (w >> k) & 1) for k, f in enumerate(fs)]
                    verify(H, raw.budget(H), R, stats)
    print("graphs", dict(sorted(stats.items())), flush=True)


def mixed():
    stats = Counter()
    for m in range(2, 6):
        for r in range(m + 1):
            for seed in (37, 38, 1881 + 10 * m + r):
                fs, _, _, _ = raw.concealed(m, 1, r, seed)
                item = raw.budget(fs)
                verify(fs, item, 2 * m - 1, stats)
    print("transformed complete bipartite", dict(sorted(stats.items())), flush=True)


def junction():
    # Rows with two independent right sides and six auxiliary
    # coordinates stand on their own. This is not a full list of D's.
    for d in (2, 3, 4):
        c = Cube(9, d)
        lines = [
            c.mul(2 << i, 3 + k) ^ c.mul(2, 3 + 2 * i + k) ^ int(k == i - 1)
            for i in (1, 2)
            for k in range(2)
        ]
        W = c.close(lines)
        assert 0 not in W
        assert bool(remainder(3, W)) == (d < 4)
        print("local", d, c.profile(W), flush=True)


def canonical():
    # Use one fresh product per ordered clause, retaining every product
    # times the third literal. Only dependent *polars* are dropped.
    for seed in (37, 38):
        _, cols, _, _, clauses = encode(seed, True)
        n = len(cols) - 1
        rng = Random(seed)
        rename = rng.sample(range(n), n)
        pairs = set()
        for j, C in enumerate(clauses, n):
            i, k, l = (rename[abs(x) - 1] for x in C)
            assert len({i, k, l}) == 3
            pairs.add(tuple(sorted((i, k))))
            pairs.add((l, j))
        for j in range(n, n + len(clauses)):
            assert sum(j in edge for edge in pairs) == 1
        print(
            "canonical",
            seed,
            n,
            len(clauses),
            len(pairs),
            "diagonal conflict",
            flush=True,
        )


if __name__ == "__main__":
    junction()
    canonical()
    mixed()
    all_graphs()
