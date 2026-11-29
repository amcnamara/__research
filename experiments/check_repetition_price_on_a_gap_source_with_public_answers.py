"""Check the parser, ordinary near-word and constants for both sides of the noise price."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, project
from public_two_copy_lists_for_gap_sat import (
    from_sat, near_word_from_regular_print, original_from_regular_print, seven_eighths_word,
)


def literal_seed():
    rng = Random(9127)
    controls = []
    sources = [[(1, 2, 3)]*5, contradictory_source()]
    for n in (6, 9, 18):
        rows = []
        for _ in range(5):
            names = rng.sample(range(1, n+1), n)
            rows.extend(tuple(v if rng.randrange(2) else -v for v in names[i:i+3]) for i in range(0, n, 3))
        sources.append(rows)
    for src in sources:
        source, _ = transformed(src, rng)
        enc = from_sat(source)
        old, check = original_from_regular_print(enc.rows)
        assert check.rows == enc.rows
        w = seven_eighths_word(old)
        answers = near_word_from_regular_print(enc.rows)
        cost = literal_score(old, w)
        assert cost <= len(source)//8
        assert literal_score(enc.rows, answers) == cost
        forbidden = Counter(tuple(sorted(map(abs, r))) for r in enc.rows if not
                            any(answers[abs(v)] == (v > 0) for v in r))
        whole = Counter(tuple(sorted(map(abs, r))) for r in enc.rows)
        assert all(count == whole[scope] == 1 for scope, count in forbidden.items())
        if cost:
            model = SharedRightCharacters(enc.rows, answers)
            assert model.word == answers and not model.patched
            assert {s for s, a in model.allowed.items() if len(model.representations[s]) == 3} == set(forbidden)
        controls.append((len(source), len(enc.rows), cost))
    for n in (4, 5, 8):
        for _ in range(60):
            rows = [tuple(v if rng.randrange(2) else -v for v in rng.sample(range(1, n+1), 3))
                    for j in range(rng.randrange(1, 90))]
            w = seven_eighths_word(rows)
            assert 8*literal_score(rows, w) <= len(rows)
    return controls


def repetitions():
    t = 1 << 25
    j = 74*t//100
    g = 1810
    A = 25 + g*(t-1)
    C = F(101, 100)
    assert C*(F(j,t) + (1-F(j,t))/128)/8 < F(3,32)
    log2_M_upper = 1 + F(5,3)*7*10**14 / (39200*F(69,100))
    assert log2_M_upper + 7 < 25 + g*j
    assert 19**2 < 9*7**2 and 7*9 < 8**2  # 19/7^(3/2) < 3/sqrt(7), sqrt(7) < 8/3.
    for b in (25, 26, 32, 48, 64, 128):
        t0 = 1 << b
        A0 = b + (71*b+35)*(t0-1)
        assert F(10,22)*A0/F(69,100)+7 < b+(71*b+35)*(74*t0//100)
        assert F(9,10)*F(11,9) >= F(11,10) and 7**9 > 3**9*2**11
        # exp(-mu/200) < 2^(-mu/200); weighted kernel <= 2*2^(-A/350).
        assert A0//350 > 110 and A0//200 > 110
        assert 15*F(1,2**105) + 200*F(1,t0) < F(1,20000)
    return A, j, log2_M_upper


def binomial_and_projections():
    states = 0
    for copies in range(1, 13):
        for w in (F(1, 5), F(1, 2), F(3, 5)):
            probs = [comb(copies, k)*w**k*(1-w)**(copies-k) for k in range(copies+1)]
            assert sum(probs) == 1 and sum(k*p for k,p in enumerate(probs)) == copies*w
            sizes = [7**(k//2) if k%2 == 0 else (3 if k == 1 else 19*7**((k-3)//2))
                     for k in range(copies+1)]
            assert all(7*s*s <= 9*7**k for k,s in enumerate(sizes))
            states += copies+1
    # Integration over spectator coordinates preserves the projected parity on the failed coordinates.
    checked = 0
    for failed in range(3):
        points = (0,) if failed == 0 else ((1, 2, 3) if failed == 1 else tuple(v|(v<<3) for v in range(1,8)))
        for spectator in range(8):
            support = tuple(v | (spectator << (3*failed)) for v in points)
            for coords in product(range(3), repeat=failed+1):
                bins = Counter(project(v, coords) for v in support)
                assert {a for a,m in bins.items() if m%2} == {((spectator >> coords[-1]) & 1) << failed}
                checked += 1
    return states, checked


if __name__ == "__main__":
    print("Original and encoded rows, exhaustive-scope incompatible cost", literal_seed())
    print("Smallest schedule exponent, level split and rational upper log support", repetitions())
    print("Independent false-clause counts and passive-coordinate tests", binomial_and_projections())
