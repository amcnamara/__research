"""A fully supported wrong pin and a cancellation test for the matching rule."""

from functools import lru_cache
from itertools import permutations, product
from random import Random

from a_false_colour_with_nonnegative_symmetric_pairs import cuts, graphs
from check_unconditioned_three_occurrence_native_sources import transformed
from choosing_a_prescribed_triple_on_two_toroidal_grids import make
from choosing_one_signed_cover_by_two_matching_parities import read, identify, attempt
from rainbow_matchings_in_the_compact_sat_source import buckets, printed_rows

# Z3 supplied these vectors. Replay uses integer sums alone.
PAIRS = (
    (
        1,
        (
            "0 0 1 1 -1 1 1 0 0 0 -1 2 1 0 0 0 1 0 "
            "0 2 -1 1 -2 2 0 1 0 0 1 0 1 0 0 1 0 0 "
            "0 0 1 0 0 1 0 1 0 0 1 0 0 0 1 0 -1 2 "
            "1 0 0 1 0 0 0 2 -1 -1 2 0 1 0 0 1 -1 1 "
            "-1 2 0 1 -1 1 1 0 0 1 0 0 0 0 1 0 1 0 "
            "0 1 0 0 1 0 1 -1 1 0 0 1 0 1 0 0 1 0 "
            "0 1 0 1 0 0 1 -1 1 0 1 0 0 1 0 0 1 0 "
            "1 0 0 0 0 1 1 0 0 0 1 0 0 0 1 1 0 0 "
            "0 0 1 0 1 0 0 0 1 0 0 1 0 1 0 1 0 0 "
            "1 1 -1 0 0 1 -1 2 0 2 0 -1 1 0 0 -1 1 1 "
            "1 0 0 2 0 -1 0 1 0 0 1 0 0 0 1 -1 0 2 "
            "1 0 0 0 0 1 0 1 0 1 1 -1 0 0 1 1 0 0 "
            "0 0 1 -1 2 0 2 -2 1 2 -1 0 0 2 -1 0 1 0 "
            "-1 0 2 -1 3 -1 2 0 -1 3 -2 0 0 1 0 0 -2 3 "
            "-2 2 1 0 0 1 1 0 0 0 1 0 2 -1 0 0 1 0 "
            "-1 1 1 0 0 1 0 1 0 1 0 0 0 0 1 0 1 0 "
            "2 3 -4 0 -2 3 -1 0 2 1 2 -2 -1 0 2 1 -1 1 "
            "1 0 0 0 1 0 0 0 1 0 1 0 0 0 1 1 0 0 "
        ),
    ),
    (
        24,
        (
            "0 0 24 4 16 4 2 11 11 2 5 17 20 4 0 4 20 0 "
            "2 15 7 7 2 15 15 7 2 2 20 2 7 2 15 20 2 2 "
            "2 15 7 15 2 7 2 7 15 2 13 9 13 4 7 2 9 13 "
            "9 13 2 9 7 8 13 2 9 7 6 11 15 2 7 15 7 2 "
            "7 15 2 2 16 6 2 2 20 7 2 15 2 20 2 2 20 2 "
            "20 2 2 15 2 7 2 2 20 13 2 9 2 20 2 2 15 7 "
            "20 2 2 9 2 13 2 7 15 7 6 11 13 2 9 15 2 7 "
            "2 20 2 7 2 15 7 15 2 15 7 2 2 7 15 2 15 7 "
            "2 2 20 20 2 2 2 20 2 2 2 20 13 2 9 2 20 2 "
            "20 2 2 9 2 13 13 6 5 9 13 2 7 2 15 13 9 2 "
            "4 13 7 11 2 11 11 7 6 2 11 11 9 4 11 2 15 7 "
            "13 9 2 9 13 2 2 2 20 13 9 2 9 13 2 13 9 2 "
            "2 2 20 11 13 0 2 9 13 13 11 0 9 6 9 11 2 11 "
            "2 7 15 15 7 2 7 15 2 7 2 15 15 2 7 2 2 20 "
            "2 20 2 2 2 20 20 2 2 9 13 2 2 2 20 2 20 2 "
            "13 9 2 2 11 11 20 2 2 11 11 2 2 2 20 11 11 2 "
            "11 11 2 2 2 20 11 11 2 11 11 2 11 11 2 2 2 20 "
            "20 2 2 2 20 2 2 2 20 20 2 2 2 2 20 2 20 2 "
        ),
    ),
)


def check_support():
    T = make(3)
    ids = range(len(T))
    allowed = {
        i for i, t in enumerate(T) if i == 2 or all(a != b for a, b in zip(t, T[2]))
    }
    assert len(allowed) == 318
    for d, data in PAIRS:
        P = list(map(int, data.split()))
        assert len(P) == len(T) and P[2] == d
        assert all(P[i] == 0 for i in set(ids) - allowed)
        if d != 1:
            assert min(P[i] for i in allowed) >= 2
        for s in (0, 1, 2):
            for J in buckets(T, ids, s).values():
                assert sum(P[i] for i in J) == d
        print("supported", len(allowed), d, min(P), max(P))


def circulate(n, P):
    return [
        (3 * i + c, 3 * ((i + t) % n) + P.get(3 * i + t, (0, 1, 2))[c], 3 * i + t)
        for i in range(n)
        for t in range(3)
        for c in range(3)
    ]


def count(n, P, fix):
    """At step i, a,c enter right vertex i and b enters i+1.
    Trace over the starting state to close the unnumbered seam.
    """
    opts = []
    for i in range(n):

        def val(t, x):
            return P.get(3 * i + t, (0, 1, 2))[x]

        opts.append(
            [
                (val(0, x), val(1, y), val(2, z))
                for x, y, z in permutations(range(3))
                if all(fix.get(3 * i + k, t) == t for k, t in enumerate((x, y, z)))
            ]
        )

    @lru_cache(None)
    def step(i, a, b, c, last):
        if i == n:
            return int((a, b, c) == last)
        return sum(
            step(i + 1, t, u, b, last) for x, t, u in opts[i] if len({a, c, x}) == 3
        )

    return sum(step(0, *z, z) for z in product(range(3), repeat=3))


if __name__ == "__main__":
    check_support()
    n = 14
    _, A, B, C, _, _ = permutations(range(3))
    for P, e, correct in [
        ({16: B, 8: C, 14: A}, 16, [1, 0, 684]),
        ({1: B, 8: C, 2: A}, 1, [685, 684, 0]),
    ]:
        T = circulate(n, P)
        assert all(cuts(G) == (len(G), len(G), 0) for G in graphs(T))
        assert [count(n, P, {e: k}) for k in range(3)] == correct
        sides, G = identify(T)
        D = {i: 0 for i in range(len(sides))}
        f = correct.index(0)
        L = []
        answers = [attempt(sides, G, D, {e: (f, B[f]), 8: p}, L, True) for p in G[8][2]]
        assert all(not r for r in answers)
        assert any(r is None for r in answers) == (e == 1)
        if e == 16:
            for seed in (37, 38):
                R, K = transformed(printed_rows(3 * n, T), Random(seed))
                assert read(R, K[9 * e + 3 * f + 1]) is False
        print("paths", e, correct, L)
