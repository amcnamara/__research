"""Same printed choices at the original and shifted word lengths."""

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from choosing_a_signed_arc_with_one_condition_on_six_terminals import read
from lifting_the_three_colour_trials_to_every_signed_row import force
from separating_two_arcs_by_a_centred_ternary_change import (
    FOUR,
    HIT,
    MISS,
    Random,
    host,
    neg,
    printed_rows,
    transformed,
)


def live():
    last = []
    for A, i in ((HIT, 22), (FOUR, 40), (MISS, 100), (host(23), 22)):
        for seed in (37, 38):
            C, K = transformed(printed_rows(3 * len(A), neg(A)), Random(seed))
            if A is MISS:
                assert read(C, K[i]) is False
                rival = K[i]
                key = K[i + 6]  # edge eleven, centred at colour two
            else:
                rival = K[i - 3]
                key = K[i]
            L = []
            W = read(C, key, L)
            assert W
            X = W | {len(W) + 1: 0, len(W) + 2: 0}
            D = force(C, key)
            assert score(D, X) == 0 and score(force(C, rival), X) == 1
            print(len(C), seed, key, rival, L, flush=True)
            if A is FOUR:
                S = Selector(X, D, seed - 37)
                j = 2 * len(X)
                assert S.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[j + 1])
    return last


if __name__ == "__main__":
    controls()
    calls(packet(), live())
