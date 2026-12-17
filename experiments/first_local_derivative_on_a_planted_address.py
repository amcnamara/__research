"""First accepting derivative on each local list of signed quadratics.

At each proposed address there are 26 independent product inputs on the
active branch, besides a spare bit. Calculate overlaps by exact 4 by 4
blocks. The two true words in --print use the reduced signed compiler.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from filtering_a_quadratic_list_on_the_other_genuine_branch import (
    N, SWITCH, admissible, folded, old, project, signed_pair, signs, table, tap)

pairs = 13
tags = range(pairs+1)
special = 6
radius = 3
identity = np.eye(4, dtype=int)


def source():
    F, base, live, law = old()
    n = N+6+2*pairs
    for j in range(N+6, n):
        F.extend((SWITCH | (1 << j) | 1, (1 << j) | a) for a in (0, 1))
    assert all(d.bit_count() == 3 and d & f == f for d, f in F)
    rng = Random(17913)
    parts = [[m | (rng.getrandbits(2*pairs) << (N+7)) for m in rows]
             for rows in base]
    rows = folded(parts)
    # At every proposed address the first six free bits still have
    # full aggregate rank, independently of all extra pairs.
    assert len({(v >> (N+1)) & 63 for v in table(rows)}) == 32
    assert live == project(rows, 1)
    assert signs((live ^ rows[0]) & 1) == 1
    assert sum(signs((j ^ rows[0]) & 1) for j in range(32)) == 0
    print("old names, clauses, live, active copies per edge and address",
          n, len(F), live, 2**(2*pairs+1))
    return F, n, parts, live, law


def near(a, b):
    # The extra linear shifts of y by the two latent bits form a shear.
    return 2*abs(a-b)


def included(a, j):
    # Discard both endpoints of the only selected pair whose interaction
    # can vary inside the small local graph of a.
    return j != special or not any(near(b, a) < 4*radius and
                                   ((a > j) != (b > j)) for b in tags)


@cache
def ray(a, e, j):
    return np.array([signs((a > j) * x * (y ^ (e >> (j % 2) & 1)))
                     for y, x in product(range(2), repeat=2)])


@cache
def test(a, e, j, discard=True):
    """Return 4 times the local commuting test, not a conditional law."""
    if discard and not included(a, j):
        return 4*identity
    v = ray(a, e, j)
    if j == special:
        return np.outer(v, v)
    return 2*(identity+np.outer(v, v)*identity[[1, 0, 3, 2]])


@cache
def overlap(a, b, e, mask):
    def block(j):
        v = ray(b, e, j)
        for c in mask:
            v = test(c, e, j) @ v
        return int(ray(a, e, j) @ v)
    return Q(prod(block(j) for j in range(pairs)), 4**((1+len(mask))*pairs))


def first(a, c, order):
    # Expand P_c times the earlier misses.
    s = [b for b in order if near(b, a) < radius]
    if c not in s:
        return []
    out = [(1, (c,))]
    for b in s[:s.index(c)]:
        out += [(-u, t+(b,)) for u, t in out]
    return out


def probe(law):
    saved, failed, changed = 0, 0, 0
    worst, joint, lead, shuffled_cost = Q(0), Q(0), Q(0), Q(0)
    asc = list(tags)
    shuffled = asc.copy()
    Random(381).shuffle(shuffled)
    for e in range(4):
        assert sum(law[e::4]) == 16
        for a, j in product(tags, range(pairs)):
            p, v = test(a, e, j), ray(a, e, j)
            assert np.array_equal(p @ p, 4*p)
            assert np.array_equal(p @ v, 4*v)
            changed += int(not np.array_equal(test(a, 0, j) @ v, 4*v))
        for a, b in product(tags, repeat=2):
            def commutes(discard):
                p = test(a, e, special, discard)
                q = test(b, e, special, discard)
                return np.array_equal(p @ q, q @ p)
            if near(a, b) < 4*radius:
                assert commutes(True)
                saved += int(not commutes(False))
            else:
                failed += int(not commutes(True))
            hit = overlap(a, a, e, (b,))
            if near(a, b) >= radius:
                assert hit <= Q(1, 2)
                worst = max(worst, hit)
            original = overlap(a, b, e, ())
            assert original == Q(1, 2**abs(a-b))
            def assigned(order):
                return sum(u*v*overlap(a, b, e, s+t)
                           for c in tags for u, s in first(a, c, order)
                           for v, t in first(b, c, order))
            left, right = assigned(asc), assigned(shuffled)
            if near(a, b) >= 2*radius:
                assert left == right == 0
            else:
                missing = sum(overlap(a, a, e, (c,)) for c in tags
                              if near(c, b) < radius <= near(c, a))
                extra = sum(overlap(b, b, e, (c,)) for c in tags
                            if near(c, a) < radius <= near(c, b))
                for paid in (left, right):
                    assert abs(original-paid)**2 <= 2*(missing+extra)
            sign = signs(a)*signs(b)
            joint += sign*original
            lead += sign*left
            shuffled_cost += sign*right
    assert saved and failed and changed and lead >= 0 and shuffled_cost >= 0 and lead != shuffled_cost
    print("paired probes, repaired noncommutations, distant failures, frozen misses",
          len(tags)**2*4, saved, failed, changed)
    print("max distant hit, original, first, shuffled", worst, joint/4, lead/4, shuffled_cost/4)


if __name__ == "__main__":
    clauses, width, shares, address, weights = source()
    probe(weights)
    if "--print" in argv:
        with patch.object(tap, "generator", admissible):
            signed_pair(clauses, width, 0, shares, address)
