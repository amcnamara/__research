"""Truth tables, signed substitutions, negative controls, and the placement arithmetic."""

from collections import Counter
from itertools import combinations, product
from random import Random

from checking_the_scope_of_one_coordinate_at_a_time import renamed
from choosing_a_safe_prohibition_with_two_inputs_per_output import change, rule
from choosing_a_satisfiable_pattern_to_forbid_by_signed_leaf_permutations import (
    rule as permute,
)
from masking_every_primary_site_with_distinct_pairs import Matrix
from recovering_a_source_word_from_one_unary_change import valid


def demo(n):
    if n <= 8:
        return Matrix(
            3,
            (
                n,
                {i + 1: (i, i + 3) for i in range(3)},
                {},
                [(0, 1, 2, 3)],
                {n - 2: (0, 0)},
                2,
            ),
        )
    assert n >= 16
    return Matrix(
        5,
        (
            n,
            {i + 1: (i, i + 5) for i in range(5)},
            {((10, 11, 12), 13): 3},
            [(5, 6, 7, 8)],
            {14: (0, 0), 15: (0, 1)},
            2,
        ),
        [(3, -4, 5)],
    )


def all_pairs(D):
    base, W = D.columns()
    ones = (1 << len(base)) - 1
    low = len(base)
    tot = 0
    for i, j in combinations(W, 2):
        if (i, j) == (1, 2):
            continue
        for x in (W[i], ones ^ W[i]):
            for y in (W[j], ones ^ W[j]):
                assert x & y
                low = min(low, (x & y).bit_count())
                tot += 1
    print("all", D.n, len(base), tot, low, flush=True)


def signed(D, seed):
    R, A, M = renamed(D.F, D.A, D.H, seed)
    live = {abs(x) for row in R for x in row}
    keys = set(map(abs, A[-1]))
    assert live == set(map(abs, M[1 : D.N + 1]))
    head = sorted(live)[:3]

    def partner(i):
        if i in live:
            return next(j for j in head if j != i and {i, j} != keys)

    move, P = rule(R, A, partner)
    i, j, a, b = move
    assert i in live and j in live and {i, j} != keys
    assert max(len(sites) for _, sites in P.values()) <= 2
    assert P.get(i) == (1, (i,)) or P.get(j) == (1, (j,))
    if D.n <= 8:
        prior = permute(R, A, partner)
        print("permutation", seed, prior and prior[0])
    rng = Random(seed + 1)
    words = {}
    trans = {}
    for _ in range(500):
        v = rng.randrange(1 << (D.m + D.n))
        if (v & 3) == 3 or (D.m == 5 and ((v >> 2) & 7) == 2):
            continue
        X = D.apply(v)
        w = {abs(M[k]): d ^ (M[k] < 0) for k, d in X.items()}
        t = w[i], w[j]
        if t in words:
            continue
        assert valid(R, w) and valid(A, w)
        z = change(P, w)
        assert valid(R, z) and valid(A, z)
        if t == (a, b):
            assert (z[i], z[j]) != t
        words[t] = w
        trans[t] = (z[i], z[j])
        if len(words) == 4:
            break
    assert len(words) == 4
    if D.n <= 8:
        # Exhaust the simultaneous update, including the two keys and dummies.
        for v in range(1 << (D.m + D.n)):
            if v & 3 == 3:
                continue
            w = {abs(M[k]): d ^ (M[k] < 0) for k, d in D.apply(v).items()}
            z = change(P, w)
            assert valid(R, z) and valid(A, z)
            if (w[i], w[j]) == (a, b):
                assert (z[i], z[j]) != (a, b)
    # Force opposite patterns, preserving the whole binary history.
    # The old substitution fails and the prohibition is unsafe on one side.
    u, v = next(
        (x, y) for x, y in combinations(range(1, 5), 2) if {x, y}.isdisjoint((i, j))
    )
    for val in (0, 1):
        extra = [
            (p * (2 * val - 1), s * u, t * v)
            for p in (i, j)
            for s, t in product((-1, 1), repeat=2)
        ]
        w = words[val, val]
        assert valid(extra, w) and not valid(extra, change(P, w))
        Q = rule(R + extra, A, partner)
        if Q:
            pair, new = Q
            assert pair[:2] != (i, j)
            z = change(new, w)
            assert valid(R, z) and valid(A, z) and valid(extra, z)
    print(
        "signed",
        D.n,
        D.N,
        D.H,
        len(R),
        len(A),
        seed,
        move,
        sorted(Counter(len(h) for c, h in P.values()).items()),
        sorted(trans.items()),
        flush=True,
    )


def trials():
    for n in (6, 8, 16, 18):
        D = demo(n)
        if n <= 8:
            all_pairs(D)
        for seed in (37, 38):
            signed(D, seed)


if __name__ == "__main__":
    trials()
