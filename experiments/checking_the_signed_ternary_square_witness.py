"""Original signs and both clocks on the square test."""

from random import Random

from a_false_colour_with_nonnegative_symmetric_pairs import cuts, graphs, instance
from check_unconditioned_three_occurrence_native_sources import transformed
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from choosing_one_signed_cover_by_two_matching_parities import read as matching
from closing_two_paths_by_extending_prescribed_colours import read as links
from finding_a_cover_by_one_ternary_equation_per_square import read
from lifting_the_three_colour_trials_to_every_signed_row import force, prior
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows
from recovering_a_cover_after_two_cancelling_paths import A, C, I, torus
from signed_and_rational_pairs_on_the_same_false_triple import core
from transporting_ternary_colours_across_a_square_grid import read as circuit


def grid(w, vertical=A):
    T = torus(w, {})
    for j, (x, y, e) in enumerate(T):
        tag = C if e % 6 == 2 else vertical if e == 1 else I
        T[j] = x, 3 * (y // 3) + tag[y % 3], e
    return T


def old():
    for T, d in ((core(), 12), (instance(), 15)):
        for seed in (37, 38):
            R, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            L = []
            assert read(R, K[4], L) is None and L == [("slope", d)]
            assert matching(R, K[4]) is None and links(R, K[4]) is None
            print("linear survives", len(R), K[4], L)


def live(w):
    T = grid(w)
    if w <= 4:
        for G in graphs(T):
            assert cuts(G) == (len(G), len(G), 0)
    last = []
    for seed in (37, 38):
        R, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
        labels = [K[10 + 3 * j] for j in range(3)]
        good = 0 if not w % 3 else 2
        if w <= 4:
            prior(RainbowSource(R))
            assert matching(R, labels[good]) is None and links(R, labels[good]) is None
        for j, k in enumerate(labels):
            L = []
            W = read(R, k, L, circuit=False)
            if j != good:
                assert W is False and L == [("slope", False)]
                continue
            assert W and L[0] == ("slope", 2 * w * w) and L[-1][1] == w * w
            X = W | {len(W) + 1: 0, len(W) + 2: 0}
            assert [score(force(R, k0), X) for k0 in labels] == [
                int(i != j) for i in range(3)
            ]
            print("word", w, seed, len(R), labels, j, L, flush=True)
            if w == 4:
                assert circuit(R, k) is None
                S = Selector(X, force(R, k), seed - 37)
                t = 2 * len(X)
                assert S.variables[t : t + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[t + 1])
        if w == 3:
            assert read(R, K[1], circuit=False) is None
            L = []
            assert read(R, K[1], L)
            assert read(R, K[37]) is None
            print("dependent request", K[1], L, "refusal", K[37], flush=True)
    return last


if __name__ == "__main__":
    controls()
    old()
    for w in (3, 4, 5, 6, 8, 9, 13, 16):
        if w == 4:
            last = live(w)
        else:
            live(w)
    calls(packet(), last)
