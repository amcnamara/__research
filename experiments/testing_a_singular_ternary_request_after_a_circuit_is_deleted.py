"""Public positives including two unequal readings of the same projected arc."""

from choosing_a_ternary_arc_after_zeroing_an_alternating_circuit import read
from putting_alternating_circuits_through_a_ternary_grid import torus, FIRST, SECOND
from choosing_a_signed_arc_with_one_condition_on_six_terminals import read as patches
from separating_two_arcs_by_a_centred_ternary_change import (
    neg,
    trivial,
    printed_rows,
    transformed,
    Random,
)
from choosing_a_square_line_by_successive_ternary_probes import Trial
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read as follow
from looking_for_a_visible_kernel_in_one_ternary_basis import read as kernels
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from lifting_the_three_colour_trials_to_every_signed_row import force


def live():
    last = []
    for A, targets in (
        (FIRST, [24]),
        (SECOND, [24]),
        (torus(1), [40]),
        (torus(3), [484, 286]),
        (torus(9), [64 + 9 * 74]),
    ):
        if len(A) < 200:
            assert trivial(A)
        T = neg(A)
        for seed in (37, 38):
            C, K = transformed(printed_rows(3 * len(A), T), Random(seed))
            for e in targets:
                idx = 9 * e + 3 * ((2 * (e % 2) + 1) % 3) + 1
                key = K[idx]
                rival = K[9 * e + 3 * (2 * (e % 2)) + 1]
                L = []
                W = read(C, key, L)
                assert W
                X = W | {len(W) + 1: 0, len(W) + 2: 0}
                D = force(C, key)
                assert score(D, X) == 0 and score(force(C, rival), X) == 1
                print(len(C), seed, e, key, rival, L, flush=True)
                if A is FIRST:
                    S = Selector(X, D, seed - 37)
                    j = 2 * len(X)
                    assert S.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                    probe(Field(S.Q), S)
                    last.append(S.variables[j + 1])
                if A is FIRST or A is SECOND:
                    assert patches(C, key) is None
                    assert follow(C, key) is None
                    assert kernels(C, key, [], cap=2) is None
                    assert kernels(C, key, Z := [], cap=3)
                    assert Trial(C, key).search(3, [])
                    print("three", Z, flush=True)
                elif len(A) <= 666:
                    assert kernels(C, key, Z := [], cap=1)
                    print("one", Z, flush=True)
                    if e in (40, 484):
                        assert follow(C, key) is None
    return last


if __name__ == "__main__":
    controls()
    calls(packet(), live())
