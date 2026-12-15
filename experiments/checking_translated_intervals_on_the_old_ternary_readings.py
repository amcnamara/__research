"""The first one-run miss, signed joint controls, and a growing helical chart."""

from separating_ternary_arcs_by_the_parity_of_crossing_chords import read, joint
from separating_two_arcs_by_a_centred_ternary_change import (
    neg,
    printed_rows,
    transformed,
    Random,
    trivial,
)
from choosing_a_signed_arc_with_one_condition_on_six_terminals import read as patch
from choosing_a_square_line_by_successive_ternary_probes import Trial
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read as follow
from looking_for_a_visible_kernel_in_one_ternary_basis import read as kernels
from sweeping_the_first_chord_visits_for_a_prescribed_arc import read as prefix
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

CASE = [
    22,
    13,
    4,
    1,
    6,
    11,
    24,
    21,
    10,
    17,
    12,
    7,
    14,
    19,
    25,
    5,
    18,
    23,
    20,
    15,
    0,
    3,
    2,
    9,
    8,
    16,
]
SWAP = [
    10,
    17,
    4,
    9,
    6,
    11,
    24,
    21,
    22,
    13,
    12,
    7,
    14,
    19,
    25,
    5,
    18,
    23,
    20,
    15,
    8,
    3,
    2,
    1,
    0,
    16,
]
EIGHT = [12, 15, 10, 13, 14, 1, 2, 5, 0, 3, 6, 9, 4, 7, 8, 11]
ELEVEN = [8, 11, 14, 17, 20, 1, 12, 15, 10, 13, 18, 21, 0, 3, 16, 19, 4, 7, 2, 5, 6, 9]


def helical(d):
    n = d * d
    A = [t for i in range(n) for t in (2 * ((i - d) % n), 2 * ((i - d + 1) % n) + 1)]
    A[0], A[1] = A[1], A[0]
    return A


def inputs():
    yield CASE, [208], 1
    yield SWAP, [100], 2
    yield EIGHT, [130, 1, 16], 2
    yield CASE, [208, 46, 121], 3
    yield CASE, [208, 46, 124], 1
    yield ELEVEN, [22, 148, 190], 1
    yield ELEVEN, [22, 148, 193], 2
    for d in (4, 5, 7, 9, 27):
        A = helical(d)
        yield A, [9 * (A[0] ^ 1) + 4], 1


def live():
    last = []
    for A, J, r in inputs():
        T = neg(A)
        if len(A) < 200:
            assert trivial(A)
        for seed in (37, 38):
            C, K = transformed(printed_rows(3 * len(A), T), Random(seed))
            pins = [K[j] for j in J]
            L = []
            if len(pins) == 1:
                W = read(C, pins[0], L, r)
            else:
                W = joint(C, pins, L, r)
            assert W and L[-1][0] == r
            X = W
            D = C
            for key in pins:
                X = X | {len(X) + 1: 0, len(X) + 2: 0}
                D = force(D, key)
            assert score(D, X) == 0
            rival = K[J[0] + 3 if J[0] % 9 == 1 else J[0] - 3]
            assert score(force(C, rival), W | {len(W) + 1: 0, len(W) + 2: 0}) == 1
            print(len(C), seed, J, pins, L, flush=True)
            if A is CASE and len(J) == 1:
                key = pins[0]
                assert follow(C, key) is None and patch(C, key) is None
                assert Trial(C, key).search(3, [])
                assert kernels(C, key, H := [])
                assert prefix(C, key)
                print("response", H)
                S = Selector(X, D, seed - 37)
                j = 2 * len(X)
                assert S.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[j + 1])
            elif A is SWAP:
                assert prefix(C, pins[0])
            elif 30 < len(A) <= 98:
                assert follow(C, pins[0]) is None
                assert kernels(C, pins[0], Z := [])
                print("response", Z)
    return last


if __name__ == "__main__":
    controls()
    calls(packet(), live())
