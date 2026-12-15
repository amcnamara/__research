"""Test all three real readings. Cross-check the linear repair in z coordinates."""

from collections import Counter
from random import Random

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from checking_the_ternary_span_and_two_link_transport import graph, ports
from choosing_two_adjacent_pairs_on_an_affine_ternary_cycle import solve as earlier
from lifting_the_three_colour_trials_to_every_signed_row import force
from looking_for_a_visible_kernel_in_one_ternary_basis import read as kernels
from reading_a_ternary_arc_when_two_negative_links_cancel import crossed
from reading_a_ternary_arc_without_a_common_centre import affine, legal
from reading_a_ternary_arc_without_a_common_centre import read as acquire
from realizing_ternary_measurements_through_dense_offsets import (
    coefficients,
    construct,
    patterns,
    read,
    repair,
    small,
)
from separating_two_arcs_by_a_centred_ternary_change import printed_rows, transformed
from spanning_ternary_flows_on_a_single_circulant_tour import read as old


def rank(n, k, pat, flips):
    a = 4 * k + 2
    lines = "FB" + "F" * (a - 2) + pat + "B" * (n - a - len(pat))
    A = {}
    for i, b in enumerate(lines):
        s = 1 if (b == "F") ^ (i in flips) else -1
        f.add(
            A,
            f.total(
                f.L(n + 1),
                f.L(i + 1),
                *(f.L((i + s * j) % n + 1, -1) for j in range(1, k + 1)),
            ),
        )
    return len(A)


def direct():
    small()
    cases = Counter()
    for k in range(2, 13):
        for _, p in patterns(k):
            for n in range(12 * k + 5, 12 * k + 16):
                changes = repair(n, k, 3 * k + 2, p)
                assert rank(n, k, p, changes) == n - 1
                if changes:
                    assert rank(n, k, p, ()) == n - 2
                cases[len(changes)] += 1
    print("changed", cases)
    assert set(cases) == {0, 1, 2}
    # The selected two positions work jointly, other choices can cost less.
    assert [rank(121, 9, "BFFF", x) for x in ((57,), (62,), (57, 62), (75,))] == [
        119,
        119,
        120,
        120,
    ]
    rng = Random(1770)
    for k in range(2, 25):
        n = 12 * k + 6
        U = [(2 * i + 1, 2 * i) for i in range(n)]
        P = ports(graph(n, k + 1))
        for _ in range(19):
            d = {j: rng.randrange(3) for j in range(2 * n)}
            d[0] = (d[0] - sum(d.values())) % 3
            e, g, h = rng.sample(range(2 * n), 3)
            L = []
            w = [construct(U, k, d, Counter((e, g, h)), t, L) for t in range(3)]
            assert len(set(L)) == 1
            for t, X in enumerate(w):
                assert legal(P, d, X) and (X[e] + X[g] + X[h]) % 3 == t
            assert all(sum(X[j] for X in w) % 3 == 0 for j in d)
    print("arbitrary", 23 * 19, flush=True)


def examples():
    for k, n in ((2, 42), (8, 114), (18, 324)):
        yield "uniform", k, n, dict.fromkeys(range(2 * n), 1)
        yield "alternate", k, n, {i: 1 - i // 2 % 2 for i in range(2 * n)}
        if k != 8:
            yield "locked", k, n, {i: 1 + i % 2 for i in range(2 * n)}
    yield "double", 9, 121, {j: int(j // 2 != 40) for j in range(242)}


def live():
    last = []
    for name, k, n, d in examples():
        assert sum(d.values()) % 3 == 0
        U = [(2 * i + 1, 2 * i) for i in range(n)]
        r = coefficients(U, k, d)
        assert all((x + r[i - 1]) % 3 for i, x in enumerate(r))
        if name == "double":
            for t in range(3):
                X = construct(U, k, d, Counter((3, 0, 1)), t, Q := [])
                assert Q[0][-1] == (57, 62)
                assert (
                    legal(ports(graph(n, k + 1)), d, X)
                    and (X[3] + X[0] + X[1]) % 3 == t
                )
        if name == "locked":
            # Even an arbitrarily long gap cannot leave the zero k-window
            # when the incoming test fails and the forward update is zero.
            assert all(
                (d[b] + d[U[(i + 1) % n][0]]) % 3 == 0 and d[b] == 1
                for i, (_, b) in enumerate(U)
            )
        c = d | {0: d[1], 1: d[0]}
        T = affine(crossed(graph(n, k + 1), 0, 1), (0, 1), c)
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            keys = []
            trace = []
            for j in (28, 31, 34):
                key = K[j]
                keys.append(key)
                W = read(C, key, L := [])
                assert W
                trace.append(L[-1])
                assert old(C, key) is None
                assert acquire(C, key, R := [], backend=earlier) is None
                assert len(R) == 2
                assert kernels(C, key, [])
                X = W | {len(W) + 1: 0, len(W) + 2: 0}
                D = force(C, key)
                assert (
                    score(D, X) == 0
                    and score(force(C, K[28 if j == 34 else j + 3]), X) == 1
                )
                if name == "alternate" and k == 2 and j == 28:
                    S = Selector(X, D, seed - 37)
                    i = 2 * len(X)
                    assert S.variables[i : i + 2] == bytes((38 - seed, seed - 37))
                    probe(Field(S.Q), S)
                    last.append(S.variables[i + 1])
            assert len(set(trace)) == 1
            print(name, len(C), seed, keys, trace[0], flush=True)
    return last


if __name__ == "__main__":
    direct()
    last = live()
    controls()
    calls(packet(), last)
