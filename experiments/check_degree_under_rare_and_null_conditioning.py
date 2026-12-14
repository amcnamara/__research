"""Rare leaves, common factors and independent high-frequency directions."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product

from degree_of_a_common_planted_column_factor import (
    cylinder_receipt,
    degree,
    high_dimension,
    image_map,
    scales,
    walsh,
)
from visible_clauses_on_two_fixed_demand_matrices import Public
from weighted_cut_paths_in_a_planted_tseitin_test import (
    bits,
    chi,
    graph,
    leaf_moment,
    subsets,
)


def restrictions(g, law):
    size = 1 << g.m
    parity = [[chi(1 << i, x) for x in range(size)] for i in range(g.m)]
    roots = g.stars[g.defect]
    assert leaf_moment(law, roots, 0, 0) == 0
    unseen = g.edges ^ roots
    zero = [leaf_moment(law, roots, 0, t) for t in subsets(unseen) if t.bit_count() <= 2]
    assert zero == [0] * 16
    hostile = [r for r in g.stars if not r & roots]
    assert [leaf_moment(law, roots, 0, r) for r in hostile] == [1, 1]
    # Degree one on all seven variables, with no positive minimum leaf probability.
    factors = []
    for j in (0, 60, 800):
        a = 1 << j
        v = [(g.m - 1) * (a * (1 + r[0]) + 1) + sum(r[1:]) for r in zip(*parity, strict=True)]
        assert degree(walsh(v)) == 1 and all(walsh(v)[1 << i] for i in range(g.m))
        rare = v[1::2]
        assert Q(sum(rare), sum(v)) == Q(1, 2 * (a + 1))
        assert Q(len(rare) * sum(x * x for x in rare), sum(rare) ** 2) == Q(7, 6)
        factors.append(v)
    # A quadratic on all the bits and two densities with actual zero events.
    factors += [
        [sum(r) ** 2 - 1 for r in zip(*parity, strict=True)],
        [1 + chi(roots, x) for x in range(size)],
        [1 - chi(roots, x) for x in range(size)],
    ]
    counts = Counter()
    for v in factors:
        d = degree(walsh(v))
        assert 1 <= d <= 2
        for live in subsets(g.edges):
            if live.bit_count() + d > 4:
                continue
            score = 0
            for a in subsets(live):
                mass, stamp, stop, val = cylinder_receipt(g, law, 4, v, live, a, d)
                assert not stop or val >= 0
                assert stamp or val == 0
                assert mass or val == 0
                score += val
                counts[bool(mass), bool(stamp), stop] += 1
            assert score == sum(walsh(v)[t] * c for t, c in law.items())
    assert any(v for (positive, signed, _), v in counts.items() if positive and not signed)
    assert any(v for (positive, _, _), v in counts.items() if not positive)
    print("ordinary mass, separating mass, stop", sorted(counts.items()))


def public(g, law):
    p = Public(g.m + 1)
    raw = []
    scores = Counter()
    seen = set()
    for order in permutations(range(g.m)):
        im = image_map(order)
        key = tuple(sorted(im[r] for r in g.stars))
        if key in seen:
            continue
        seen.add(key)
        # The root has the extra zero-based public bit, here pinned to one.
        scopes = [
            tuple(2 + j for j in bits(im[t])) + ((1,) if i == g.defect else ())
            for i, t in enumerate(g.stars)
        ]
        clauses = [
            tuple((-1) ** v * j for v, j in zip(word, row, strict=True))
            for row in scopes
            for word in product((0, 1), repeat=3)
            if sum(word) % 2
        ]
        mask = p.mask(clauses)
        rows, pins = p.decode(p.trial(mask, 0, 1))
        assert pins == {1: 1} and len(rows) == 20
        assert all(p.project(p.trial(mask, 0, 0), (0,) * (g.m + 1)))
        values = []
        for x in range(1 << g.m):
            full = 2 * x + 1
            value = sum(all((full >> (abs(y) - 1)) & 1 == int(y < 0) for y in c) for c in rows)
            assert value == sum(chi(t, x) != (-1 if t.bit_count() == 2 else 1) for t in key)
            values.append(value)
        assert min(values) == 1
        raw.append(values)
        trial = [z - 1 for z in values]
        f = walsh(trial)
        assert degree(f) == 3
        # Every own row defeats its own placement. Compare a *fixed* placement.
        assert sum(f[im[t]] * v for t, v in law.items()) == -len(values)
        scores[Q(sum(f[t] * v for t, v in law.items()), len(values))] += 1
    assert min(scores) == -1 and max(scores) > 0
    assert high_dimension(raw, 3) == 0
    print("forced rows on own and fixed placements", len(seen), sorted(scores.items()))
    return raw


def mix(raw):
    # Three high-frequency directions summing to zero in a plane. For each
    # unshifted row H, average to H-1/2 (all values here scaled by two).
    assert len(raw) >= 6
    tail = [(1, 0), (0, 1), (-1, -1)]
    common = [[2 * z - 1 for z in row] for row in raw[:6]]
    groups = []
    for a, b in tail:
        group = [[2 * z + a * chi(15, x) + b * chi(63, x) for x, z in enumerate(v)] for v in common]
        assert min(map(min, group)) >= 0
        groups.append(group)
    factors = [v for group in groups for v in group]
    assert high_dimension(factors, 3) == 2
    assert high_dimension(factors, 4) == 1
    assert high_dimension(factors, 6) == 0
    for i in range(6):
        assert all(sum(row[i][x] for row in groups) == 6 * z for x, z in enumerate(common[i]))
    sums = [[x + y + z for x, y, z in zip(*choice, strict=True)] for choice in product(*groups)]
    assert min(map(min, sums)) >= 0 and high_dimension(sums, 3) == 0
    assert all(degree(walsh(r)) == 3 for r in sums)
    print("tail ranks at 3/4/6", 2, 1, 0, "three-term vertices", len(sums))


if __name__ == "__main__":
    for m in (2**19, 2**19 + 17, 2**34):
        for d in (3, m // 512):
            for z in (1, 17, 101):
                assert scales(m, z, d) == m * z
    g = graph(split=True)
    law = g.moments(4)
    restrictions(g, law)
    mix(public(g, law))
