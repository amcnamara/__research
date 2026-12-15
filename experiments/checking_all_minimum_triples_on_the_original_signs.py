"""Compare first and all minimum switchings before and after lifting."""

from collections import defaultdict

from checking_the_permuted_ternary_heads_on_the_original_requests import (
    fixture,
    three_tail,
)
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
from checking_translated_intervals_on_the_old_ternary_readings import CASE, EIGHT
from choosing_a_square_line_by_successive_ternary_probes import Trial
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import read as cactus
from extending_a_prescribed_ternary_colour_along_opposite_pairs import ALLOWED
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read as follow
from lifting_the_three_colour_trials_to_every_signed_row import force
from looking_for_a_visible_kernel_in_one_ternary_basis import read as kernels
from reading_a_ternary_arc_when_two_negative_links_cancel import crossed
from reading_three_unavoidable_reversals_on_a_ternary_chart import read, reversals
from routing_an_unavoidable_equal_triple_through_switches import N0
from routing_an_unavoidable_equal_triple_through_switches import packet as instance
from separating_two_arcs_by_a_centred_ternary_change import MISS, trivial


def signed_words(B, N):
    P = ports(B)
    S = set(N)
    order = []
    V = set()
    while len(order) < len(P):
        p = max((r for r in P if r not in order), key=lambda r: len(V.intersection(r)))
        order.append(p)
        V.update(p)
    W = {}
    d = []
    for p in order:
        D = defaultdict(list)
        J = [i for i in p if i in W]
        K = [i for i in p if i not in W]
        for row in ALLOWED:
            X = {
                j: (-x) % 3 if j in S and i < 2 else x
                for i, (j, x) in enumerate(zip(p, row))
            }
            D[tuple(X[j] for j in J)].append({j: X[j] for j in K})
        W.update(X)
        d.append((D, J))

    def rec(i, W):
        if i == len(d):
            yield W
            return
        D, J = d[i]
        for H in D.get(tuple(W[j] for j in J), ()):
            yield from rec(i + 1, W | H)

    yield from rec(0, {})


def check(B, C):
    U = set().union(*C)
    V = set(B)
    D = set(B)
    for X in signed_words(B, C[0]):
        if (X[C[0][0]] + X[C[0][1]] + X[C[0][2]]) % 3:
            raise ValueError(X)

        V = {j for j in V if not X[j]}
        if any(not X[j] for j in U):
            D = {j for j in D if not X[j]}
            if not D:
                return [], []
    return sorted(D - V), sorted(V)


def verify():
    for A, pair, count in ((MISS, (3, 4), 14), (CASE, (22, 5), 24)):
        B = crossed(A, *pair)
        groups = set()
        for j in B:
            N = set(pair) | {j}
            S = {e: 1 + (e in N) for e in B}
            C = tuple(T for T, _ in reversals(ports(B), S))
            if C:
                groups.add(C)
        assert len(groups) == count
        assert all(check(B, C) == ([], []) for C in groups)
        print("movable", len(A) // 2, count, flush=True)
    # Verify the orbit against every vertex switching, including a global reversal.
    assert trivial(EIGHT)
    neg = set(N0)
    V = []
    for s in range(256):
        T = {e for e in EIGHT if ((s >> (e // 2)) ^ (s >> (EIGHT.index(e) // 2))) & 1}
        V.append(neg ^ T)
    assert [R for R in V if len(R) <= 3] == [neg, neg]
    words = list(signed_words(EIGHT, N0))
    assert len(words) == 21
    assert [tuple(X[j] for j in range(16)) for X in words if X[6] == 1] == [
        (0, 0, 0, 0, 1, 2, 1, 1, 1, 2, 0, 1, 0, 0, 0, 0)
    ]
    print("eight", len(words), flush=True)


def live():
    last = []
    for seed in (37, 38):
        C, K = instance(EIGHT, N0, seed)
        key = K[58]
        L = []
        W = read(C, key, L)
        assert W and L[0][-2:] == (3, 1) and L[1][-2:] == (0, 1) and L[-1][-1]
        assert (
            cactus(C, key)
            and follow(C, key)
            and kernels(C, key, [])
            and Trial(C, key).search(3, [])
        )
        X = W | {len(W) + 1: 0, len(W) + 2: 0}
        D = force(C, key)
        assert score(D, X) == 0 and score(force(C, K[55]), X) == 1
        S = Selector(X, D, seed - 37)
        k = 2 * len(X)
        assert S.variables[k : k + 2] == bytes((38 - seed, seed - 37))
        probe(Field(S.Q), S)
        last.append(S.variables[k + 1])
        print("eight", len(C), seed, key, L, flush=True)
        for n in (7, 8, 10, 11, 13, 31, 32, 50, 127, 128):
            C, K = instance(graph(n, 2), (0, 1, 2), seed)
            L = []
            W = read(C, K[4], L)
            assert L[0][-2:] == (9, 4) and L[1][1] == 6
            if n % 3 == 1:
                assert W is False and L[-1][-2:] == (0, 0)
            else:
                assert W and L[1][-2:] == (2, 0) and L[-1][0] == "zero"
                assert score(force(C, K[4]), W | {len(W) + 1: 0, len(W) + 2: 0}) == 0
            print("steps", n, seed, K[4], L, flush=True)
        for d, early in [(3, True), (3, False), (9, False)]:
            C, K = fixture(d, seed, early)
            L = []
            assert read(C, K[58]) is None
            W = read(C, K[58], L, backend=three_tail)
            assert W and len(set(L[-1][2])) == 3
            assert score(force(C, K[58]), W | {len(W) + 1: 0, len(W) + 2: 0}) == 0
            print("spaced", len(C), seed, K[58], L[-2:], flush=True)
    return last


if __name__ == "__main__":
    verify()
    last = live()
    controls()
    calls(packet(), last)
