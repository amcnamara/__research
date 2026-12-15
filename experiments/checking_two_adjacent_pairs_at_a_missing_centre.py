"""Forward and reflected responses, actual changed links and signed controls."""

from collections import Counter
from random import Random

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_affine_ternary_words_before_and_after_rejoining import fixture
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
from choosing_two_adjacent_pairs_on_an_affine_ternary_cycle import (
    impose,
    response,
    sensors,
    solve,
)
from lifting_the_three_colour_trials_to_every_signed_row import force
from looking_for_a_visible_kernel_in_one_ternary_basis import read as kernels
from reading_a_ternary_arc_when_two_negative_links_cancel import crossed
from reading_a_ternary_arc_when_two_negative_links_cancel import read as centred
from reading_a_ternary_arc_without_a_common_centre import affine, read
from separating_two_arcs_by_a_centred_ternary_change import (
    MISS,
    printed_rows,
    transformed,
)
from testing_the_actual_affine_values_on_two_step_links import solve as step


def direct():
    rng = Random(1756)
    ranks = tests = 0
    for k in range(2, 16):
        for n in range(2 * k + 4, 4 * k + 8):
            M = n - 2 * k - 4
            r = list(response(k, M))
            U = [(2 * i + 1, 2 * i) for i in range(n)]
            d = {j: rng.randrange(3) for j in range(2 * n)}
            d[0] = (d[0] - sum(d.values())) % 3
            cost = sensors(U, k, d)
            for j in range(M + 1):
                s = k + 2 + j
                A = impose(U, k, d, s, 0, 1, 2, 0, all_rows=True)
                B = {}
                for x, y in A:
                    f.add(B, (x >> 1, y >> 1))
                assert len(B) == 2 * n - 2 - int(r[j] == r[M - j])
                if r[j] != r[M - j]:
                    assert (f.solution(A) is None) == bool(cost[s])
                    tests += 1
                ranks += 1
        n = 13 * k + 12
        U = [(2 * i + 1, 2 * i) for i in range(n)]
        P = ports(graph(n, k + 1))
        for _ in range(12):
            g, h, c = rng.sample(range(2 * n), 3)
            e = rng.choice([g, h, rng.randrange(2 * n)])
            grad = [rng.randrange(3) for i in range(n)]
            delta = {
                j: (grad[(i + k + l) % n] - grad[i] + int(j in (c, g, h))) % 3
                for i, row in enumerate(U)
                for l, j in enumerate(row)
            }
            assert any(sensors(U, k, Counter((e, g, h))))
            L = []
            words = [solve(P, delta, e, g, h, t, L) for t in range(3)]
            assert all(words) and len(set(L)) == 1
            assert all(sum(X[j] for X in words) % 3 == 0 for j in range(2 * n))
    print("rank, affine, shifted triples", ranks, tests, 14 * 12, flush=True)


def cases():
    yield "old", MISS, 3, 11, 0, 11
    yield "small", graph(11, 3), 0, 4, 1, 2
    for k, n in [(2, 38), (3, 51), (5, 90), (12, 180), (14, 196), (18, 324)]:
        yield "wide", graph(n, k + 1), 0, 1, 2, 3


def trials():
    last = []
    for name, A, g, h, c, e in cases():
        B = crossed(A, g, h)
        T = affine(B, (g, h), {c: 1})
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            L = []
            flags = []
            keys = []
            for q in (1, 4, 7):
                key = K[9 * e + q]
                keys.append(key)
                if name == "wide":
                    W = read(C, key, L, backend=solve)
                else:
                    W = read(C, key, L)
                assert W and centred(C, key) is None
                X = W | {len(W) + 1: 0, len(W) + 2: 0}
                D = force(C, key)
                assert (
                    score(D, X) == 0 and score(force(C, K[9 * e + (q + 3) % 9]), X) == 1
                )
                flags.append(bool(kernels(C, key, [])))
                if name == "old" and q == 1:
                    S = Selector(X, D, seed - 37)
                    k = 2 * len(X)
                    assert S.variables[k : k + 2] == bytes((38 - seed, seed - 37))
                    probe(Field(S.Q), S)
                    last.append(S.variables[k + 1])
            assert all(flags)
            if name == "wide":
                assert len({x for x in L if x[0] == "pair"}) == 1
            print(name, len(C), seed, keys, L[-1], flush=True)
    for n in (8, 17, 129):
        r = 1 + (2 * n - 2) % 3
        for seed in (37, 38):
            C, K, e = fixture(n, r, seed)
            L = []
            keys = []
            for v in range(3):
                key = K[9 * e + 3 * ((v + 2) % 3) + 1]
                keys.append(key)
                W = read(C, key, L, backend=step)
                assert W is False if v == 0 else bool(W)
                if n == 8:
                    assert bool(read(C, key)) == bool(W)
            print("short", len(C), seed, keys, L[-1], flush=True)
    return last


if __name__ == "__main__":
    direct()
    last = trials()
    controls()
    calls(packet(), last)
