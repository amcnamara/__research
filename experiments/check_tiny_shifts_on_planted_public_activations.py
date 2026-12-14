"""Cheap controls for the planted lower bound. No assumption of a real LP solver."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product

from visible_clauses_on_two_fixed_demand_matrices import Public
from weighted_cut_paths_in_a_planted_tseitin_test import (
    bits,
    chi,
    graph,
    leaf_moment,
    path_costs,
    subsets,
)


def law_control(g):
    law = g.moments(3)
    count = empty = 0
    for j in subsets(g.edges):
        if j.bit_count() > 3:
            continue
        for a in subsets(j):
            mass = leaf_moment(law, j, a, 0)
            assert mass >= 0
            empty += int(mass == 0)
            for t in subsets(g.edges ^ j):
                value = leaf_moment(law, j, a, t)
                if (j | t).bit_count() <= 3:
                    assert abs(value) <= mass
                if t and t not in g.cuts(j):
                    assert value == 0
                count += 1
    print("cylinders", g.m, count, empty)
    return law


def cutoff():
    g = graph()
    law = law_control(g)
    assert leaf_moment(law, 7, 0, 0) == 0
    terms = [leaf_moment(law, 7, 0, t) for t in (24, 40, 48)]
    assert terms == [1, 1, 1]
    # Positive conditional density, arbitrarily weak bias. Dropping the tail is unsound.
    small = Q(1, 2**80)
    pdf = [8 * (x & 7 == 0) * (1 - small * chi(24, x)) for x in range(64)]
    assert sum(pdf) == 64 and min(pdf) == 0
    assert (
        sum(sum(coeff * chi(t, x) for t, coeff in law.items()) * p for x, p in enumerate(pdf)) / 64
        == -small
    )
    print("zero leaf normalized tails", terms, "negative", -small)
    assert path_costs(7) == (24576, 4608, 5040)
    assert path_costs(10) == (61440, 149904, 151200)
    print("path mass 24576/5040 then 61440/151200, failing paths on 432 then 1296 roots")


def residuals():
    g = graph(cube=True, split=True)
    failures = biggest = 0
    labels = set()
    for j in subsets(g.edges):
        live, r = g.close(j)
        assert live == j | g.touch[r]
        if j:
            biggest = max(biggest, Q(live.bit_count(), j.bit_count()))
        if any(t.bit_count() == 1 for t in g.cuts(j)):
            failures += 1
        labels.add(live)
        assert not any(t.bit_count() == 1 for t in g.cuts(live))
    checked = 0
    for live in labels:
        admissible = {t for t in g.cuts(live)}
        sides = {g.cut[u] & ~live for u in g.small if not u & g.close(live)[1]}
        assert sides - {0} == admissible
        for t in admissible:
            # Split a smaller cut side into connected components in the surviving graph.
            u = min((u for u in g.small if g.cut[u] & ~live == t), key=int.bit_count)
            cnt = size = 0
            while u:
                c = u & -u
                while g.cut[c] & g.touch[u ^ c] & ~live:
                    boundary = g.cut[c] & g.touch[u ^ c] & ~live
                    edge = boundary & -boundary
                    c |= sum(1 << i for i, s in enumerate(g.stars) if s & edge)
                w = (g.cut[c] & ~live).bit_count()
                assert w >= 2 and c.bit_count() <= 128 * w
                size += w
                cnt += 1
                u ^= c
            assert 2 * cnt <= size == t.bit_count()
            checked += 1
    print("prune", len(g.peel), failures, len(labels), biggest, checked)


def public():
    g = graph(split=True)
    law = law_control(g)
    assert all(law[s] == (-1 if i == g.defect else 1) for i, s in enumerate(g.stars))
    p = Public(8)
    words = tuple(product((0, 1), repeat=8))
    activated = set()
    alphabet = tuple(p.clauses)
    for x in words:
        bad = [c for c in alphabet if all(x[abs(t) - 1] == int(t < 0) for t in c)]
        lost = p.mask(bad)
        active = ((1 << len(alphabet)) - 1) ^ lost
        rhs = p.trial(active, 0, x[0])
        assert all(p.project(rhs, x)) and lost.bit_count() == 56
        activated.add(active)
    assert len(activated) == 256
    # Enumerate public injections modulo repeats of the same ordered clause set.
    count = Counter()
    tests = 0
    for sign in (0, 1):
        shown = set()
        for order in permutations(range(2, 9)):
            roles = [
                tuple(order[j] for j in bits(t)) + ((1,) if i == g.defect else ())
                for i, t in enumerate(g.stars)
            ]
            constraints = [
                tuple(a * (-1) ** b for a, b in zip(scope, x, strict=True))
                for i, scope in enumerate(roles)
                for x in product((0, 1), repeat=3)
                if sum(x) % 2 != sign * (i == g.defect)
            ]
            mask = p.mask(constraints)
            if mask in shown:
                continue
            for trial in (0, 1):
                rhs = p.trial(mask, 0, trial)
                clauses, pins = p.decode(rhs)
                assert pins == {1: trial} and len(clauses) == 20
                assert all(p.project(rhs, (trial,) + (0,) * 7)) == (trial == sign)
                if not shown:
                    assert any(all(p.project(rhs, x)) for x in words) == (trial == sign)
                if trial == sign:
                    continue
                for x in words:
                    if x[0] != trial:
                        continue
                    errors = sum(all(x[abs(y) - 1] == int(y < 0) for y in c) for c in clauses)
                    degree = sum(
                        sum(x[a - 1] for a in scope) % 2 != sign * (i == g.defect)
                        for i, scope in enumerate(roles)
                    )
                    assert degree == errors and errors % 2 == 1
                    count[errors] += 1
            shown.add(mask)
        tests += len(shown)
    print("public maxima", len(activated), "distinct forced rows", tests, "wrong counts", count)


def scales():
    # Directed bounds in binary exponents, including two floors for the depth limits.
    # N >= 2^(2^25 z) m^2,  rho = 2^(2^14 z), path budget includes 2^m assignments
    # per family and 2^m compositions. m >= 2^19.
    for z in (1, 2, 101):
        for m in (2**19, 2**19 + 37, 2**32):
            length = m * z
            degree = m // 256
            stop = m // 2**18
            assert 194 * stop <= degree // 2
            assert 32 * 128 * stop < 2 * m // 3
            assert m - (degree // 2) * 2**14 * z <= -15 * length
            # log_2 sqrt(z) <= z/2. Charge 2^541 for cut count and level loss per edge.
            assert 541 + z + 2**14 * z - 2**24 * z <= -(2**23) * z
            assert length + 2 * m - stop * 2**23 * z <= -8 * length
    print("integer scale checks passed")


if __name__ == "__main__":
    scales()
    cutoff()
    residuals()
    public()
