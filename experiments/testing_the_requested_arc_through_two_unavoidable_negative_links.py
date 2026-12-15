"""Verify the recovered choices on both mixed prints and the old loss checks."""

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from checking_the_ternary_span_and_two_link_transport import exact, graph
from checking_translated_intervals_on_the_old_ternary_readings import CASE, EIGHT
from choosing_a_square_line_by_successive_ternary_probes import Trial
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import read as cactus
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read as follow
from lifting_the_three_colour_trials_to_every_signed_row import force
from looking_for_a_visible_kernel_in_one_ternary_basis import read as kernels
from putting_alternating_circuits_through_a_ternary_grid import torus
from reading_a_ternary_arc_when_two_negative_links_cancel import (
    cross,
    crossed,
)
from reading_a_ternary_arc_when_two_negative_links_cancel import read as recover
from separating_two_arcs_by_a_centred_ternary_change import (
    MISS,
    Random,
    printed_rows,
    transformed,
    trivial,
)
from spanning_ternary_flows_on_a_single_circulant_tour import read
from testing_the_sum_of_three_rejoined_ternary_arcs import sum3


def empty(P, e, g, h, v, log):
    # Independent small check only. Keep the actual rejoined labels.
    if len(P) > 8:
        return None
    states = list(exact(P, {g: 0}))
    log.append(("all", len(states)))
    if all((X[e] + X[g] + X[h]) % 3 != v for X in states):
        return False
    return None


def inputs():
    yield "tail", MISS, 3, 4, 11
    yield "zero", MISS, 3, 11, 11
    yield "old", CASE, 22, 5, 23
    yield "sweep", EIGHT, 1, 14, 0
    for h in (1, 2):
        yield "grid", torus(h), 2, 27, 5
    for n in (11, 19, 27, 43, 115):
        yield "three", graph(n, 3), 0, 4, 2
    for n, d in ((8, 3), (11, 5), (17, 5), (25, 5), (144, 12), (729, 27)):
        yield "step", graph(n, d), 0, n // 2 * 2, 2 * d - 1


def live():
    last = []
    for name, A, g, h, e in inputs():
        T = cross(A, g, h)
        if name in ("tail", "old", "grid", "three", "sweep"):
            assert trivial(crossed(A, g, h))
        j = 9 * e + 3 * ((2 * (e % 2) + 1) % 3) + 1
        for seed in (37, 38):
            C, K = transformed(printed_rows(3 * len(A), T), Random(seed))
            key = K[j]
            L = []
            W = read(C, key, L)
            if name == "zero":
                assert W is None and cactus(C, key) is False
                assert recover(C, key, L, backend=empty) is False and L[-1] == (
                    "all",
                    47,
                )
                print(name, len(C), seed, key, L, flush=True)
                continue
            if name == "sweep":
                assert W is None
                W = recover(C, key, L, backend=sum3)
            assert W
            if name in ("tail", "old"):
                assert follow(C, key) is None and cactus(C, key)
                assert kernels(C, key, L)
                assert Trial(C, key).search(3, [])
            if name == "three":
                assert L[1][0] == "shift"
                if len(A) <= 86:
                    assert cactus(C, key) is None and follow(C, key) is None
                    assert kernels(C, key, R := []) and len(R[-1][3]) == 3
            if name == "tail":
                assert L[2][0] == "tails" and set(L[2][1:]) == {1, 2}
            if name == "step":
                assert L[1][0] == "shift"
            X = W | {len(W) + 1: 0, len(W) + 2: 0}
            D = force(C, key)
            assert score(D, X) == 0
            rival = K[j + 3 if j % 9 == 1 else j - 3]
            assert score(force(C, rival), X) == 1
            print(name, len(C), seed, j, key, L, flush=True)
            if name == "tail":
                S = Selector(X, D, seed - 37)
                k = 2 * len(X)
                assert S.variables[k : k + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[k + 1])
    return last


if __name__ == "__main__":
    controls()
    calls(packet(), live())
