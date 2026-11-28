"""Exact block conditionals for the ordered quartet observations on the affine path."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, exp, log
from random import Random

from helper_summed_affine_switch_walk import CollapsedLaw, coin, quartet_rows


def block_odds(n, size, outside_errors, epsilon):
    a = (1+epsilon)/2
    theta = a*a*epsilon
    return epsilon**(-n//8)*theta**outside_errors*((1+theta)/2)**size


def block_update(n, heads, word, epsilon, rng):
    """Resample the switch and the given head indices together at fixed other old bits."""
    heads = tuple(heads)
    if n % 8 or len(set(heads)) != len(heads) or any(not 0 <= i < n for i in heads):
        raise ValueError("expected registered size and distinct zero-based head indices")
    mask = sum(1 << i for i in heads)
    outside = n-len(heads)-(word & ((1 << n)-1) & ~mask).bit_count()
    odds = block_odds(n, len(heads), outside, epsilon)
    y = coin(odds/(1+odds), rng)
    a = (1+epsilon)/2
    error_odds = a*a*epsilon if y else F(1)
    word &= ~mask
    for i in heads:
        word |= (1-coin(error_odds/(1+error_odds), rng)) << i
    return word, y


def stable_switch_probability(n, h, log_epsilon, adaptive):
    a = (1+exp(log_epsilon))/2
    log_theta = log_epsilon+2*log(a)
    log_u = log((1+exp(log_theta))/2)
    trials = n if adaptive else n-h
    total = 0.
    for d in range(trials+1):
        outside = max(0, d-h) if adaptive else d
        x = -n/8*log_epsilon+outside*log_theta+h*log_u
        p = 1/(1+exp(-x)) if x >= 0 else exp(x)/(1+exp(x))
        total += comb(trials, d)/2**trials*p
    return total


def main():
    n, epsilon = 8, F(1, 16)
    a = (1+epsilon)/2
    theta = a*a*epsilon
    rng = Random(12754)
    law = CollapsedLaw(quartet_rows(n), epsilon)
    # Sum the generic literal weights over every possible block interior.
    weights = [[law.weight(w, y) for w in range(1 << n)] for y in range(2)]
    compared = 0
    for h in range(n+1):
        sets = list(combinations(range(n), h))
        for heads in rng.sample(sets, min(5, len(sets))):
            mask = sum(1 << i for i in heads)
            outside_word = rng.getrandbits(n) & ~mask
            errors = n-h-outside_word.bit_count()
            allowed = [w for w in range(1 << n) if w & ~mask == outside_word]
            z0, z1 = (sum(wt[w] for w in allowed) for wt in weights)
            assert z1/z0 == block_odds(n, h, errors, epsilon)
            for w in allowed:
                d = h-(w & mask).bit_count()
                assert weights[0][w]/z0 == F(1, 2**h)
                assert weights[1][w]/z1 == theta**d/(1+theta)**h
                compared += 2
            result, y = block_update(n, heads, outside_word, epsilon, rng)
            assert y in (0, 1) and result & ~mask == outside_word
    le = -356*log(2)
    lt = le+2*log((1+exp(le))/2)
    lu = log((1+exp(lt))/2)
    exogenous = (le/8-lt/2)/(lu-lt/2)
    adaptive = (le/8-lt/2)/(lu-lt)
    assert .75 < exogenous < .76 and .375 < adaptive < .39
    print(f"{compared} exact block-interior weights, critical fractions {exogenous:.9f}, {adaptive:.9f}")
    for chosen, fractions in ((False, (.70, .75, .76, .80)), (True, (.33, .37, .38, .43))):
        ps = [stable_switch_probability(1024, round(1024*x), le, chosen) for x in fractions]
        assert ps == sorted(ps)
        print("Targeted" if chosen else "Exogenous", "single switch probabilities", [round(p, 7) for p in ps])


if __name__ == "__main__":
    main()
