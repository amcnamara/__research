"""Check actual switched masks, residual starts and the common-sign quantifier."""

from collections import Counter
from fractions import Fraction as Q

from common_signs_after_a_conditional_cut_exposure import (
    component_counts,
    directed_bounds,
    signed_leaf,
    signed_rows,
    smaller_cut,
)
from visible_clauses_on_two_fixed_demand_matrices import Public
from weighted_cut_paths_in_a_planted_tseitin_test import chi, graph, subsets


def lost(C, x):
    return sum(all(int(y < 0) == (x >> (abs(y) - 1) & 1) for y in c) for c in C)


def switches(g):
    p = Public(g.m + 1)
    p2 = Public(2 * g.m + 1)
    for sign in (0, 1):
        direct = set()
        doubled = set()
        groups = set()
        for f in range(g.edges + 1):
            y = p.mask(signed_rows(g, f, sibling=sign))
            z = p2.mask(signed_rows(g, f, double=True, sibling=sign))
            direct.add(y)
            doubled.add(z)
            rows, pin = p.decode(p.trial(y, 0, 1 - sign))
            other, _ = p2.decode(p2.trial(z, 0, 1 - sign))
            assert pin == {1: 1 - sign} and len(rows) == len(other) == 4 * g.v
            assert all(p.project(p.trial(y, 0, sign), [sign] + [(f >> j) & 1 for j in range(g.m)]))
            assert all(p2.project(p2.trial(z, 0, sign), [sign] + [0] * (2 * g.m)))
            loss = []
            for x in range(g.edges + 1):
                word = (x << 1) | (1 - sign)
                pair = word | ((g.edges ^ x) << (g.m + 1))
                value = lost(rows, word)
                assert value == lost(other, pair) > 0
                loss.append(value)
            groups.add(tuple(loss))
        assert (len(direct), len(doubled), len(groups)) == (16, 128, 16)
        print(
            "sibling",
            sign,
            "signed masks",
            len(direct),
            "doubled",
            len(doubled),
            "column comparisons",
            (g.edges + 1) ** 2,
        )


def conditional(g):
    law = g.moments(4)
    root = g.stars[g.defect]
    # Degree two, both arms change after exposing the first answer.
    vals = [(2 + chi(root, x)) for x in range(g.edges + 1)]
    census = Counter()
    for table in (
        vals,
        [1 + chi(root, x) for x in range(g.edges + 1)],
        [12 + sum(chi(x, t) for t in (1, 2, 4, 8, 16, 32, 64, root)) for x in range(g.edges + 1)],
    ):
        for live in subsets(g.edges):
            if live.bit_count() > 2:
                continue
            for a in subsets(live):
                ans = signed_leaf(g, law, 4, table, live, a, 4)
                if ans is None:
                    census["ordinary zero"] += 1
                else:
                    stop, zero, _, _ = ans
                    census["stop" if stop else "continue"] += 1
                    census["zero signed values"] += zero
    assert all(census[v] for v in ("ordinary zero", "stop", "continue", "zero signed values"))
    print("conditional signs", sorted(census.items()))


def marked(g):
    labels = {g.close(j) for j in subsets(g.edges)}
    kinds = Counter()
    for live, _ in labels:
        for t in g.cuts(live):
            u = smaller_cut(g, live, t)
            a, b = component_counts(g, live, u)
            assert 2 * a + 3 * b <= t.bit_count()
            kinds[a, b] += 1
    assert any(a and b for a, b in kinds)
    print("cut tests", len(labels), sum(kinds.values()), sorted(kinds.items()))


def common(g):
    assert g.v == 9 and g.m == 13
    law = g.moments(3)
    p = Public(g.m + 1)
    # Normalize each shifted count by 9/2-1. All nine cut coefficients
    # have magnitude 1/7 on the shared placement. Use moment exponent two.
    assert Q(9, 7) > 1 and Q(9, 49) < Q(1, 4)
    by_boundary = {}
    for f in range(g.edges + 1):
        z = sum(((f & t).bit_count() % 2) << j for j, t in enumerate(g.stars))
        by_boundary.setdefault(z, []).append(f)
    assert len(by_boundary) == 256 and all(len(a) == 32 for a in by_boundary.values())
    common_signs = set(range(g.edges + 1))
    histogram = Counter()
    for u, choices in sorted(by_boundary.items(), reverse=True):
        a = choices[0]
        mask = p.mask(signed_rows(g, a))
        rows, pin = p.decode(p.trial(mask, 0, 1))
        assert len(rows) == 36 and pin == {1: 1}
        assert all(p.project(p.trial(mask, 0, 0), [0] + [(a >> j) & 1 for j in range(g.m)]))
        # Signed evaluation of H_a-1 under every translated law. The
        # external signs are indexed by f, independently of the factor a.
        neg = set()
        for v, group in by_boundary.items():
            f = group[0]
            score = 7 - sum(
                chi(t, a ^ f) * (-1 if j == g.defect else 1) * law[t] for j, t in enumerate(g.stars)
            )
            assert score == 2 * ((u ^ v).bit_count() - 1)
            histogram[score // 2] += len(group)
            if score < 0:
                neg.update(group)
        assert neg == set(choices)
        if not u:
            assert common_signs == set(choices)
        common_signs -= neg
    assert not common_signs
    print("shifted count on common signs", sorted(histogram.items()))


def constants():
    for m in (2**19, 2**19 + 25, 2**34):
        for d in (3, m // 512):
            for L in (1, m // 2**18):
                directed_bounds(m, d, L)
    a = [1000, 525, 246, 86, 0]
    assert all(100 * (a[j - 1] + 2 * a[j + 1]) >= 283 * a[j] for j in (1, 2, 3))
    for n in range(6, 25):
        assert (17 * n - 95) * 4096 > 17 * 38**2


if __name__ == "__main__":
    constants()
    g = graph(split=True)
    switches(g)
    conditional(g)
    big = graph(cube=True, split=True)
    marked(big)
    common(big)
