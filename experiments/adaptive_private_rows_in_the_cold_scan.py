"""Bound the physical 341/342 row at arbitrary controls and spacer boundaries."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd

from cold_selector_votes_from_boolean_histories import A, INDEX, SCORE, STATES, atom


UNIT = 2**60
UPPER = F(54, 100000)
LOWER = F(66, 100000)


def ceiling(n, d):
    return -(-n // d)


@lru_cache(None)
def actions(truth):
    """Every allowable conditional at the currently selected physical site."""
    rows = []
    for word in STATES:
        updates = []
        for site in range(4):
            choices = tuple(INDEX[word[:site] + (i,) + word[site+1:]] for i in range(3))
            options = set()
            for c in ((0, 1) if truth is None else (truth,)):
                for exterior in (range(3) if site in (0, 3) else (None,)):
                    weights = [atom(STATES[i], c, (0, 0)) for i in choices]
                    if exterior is not None:
                        weights = [w*(A+(j == exterior)) for j, w in enumerate(weights)]
                    divisor = gcd(gcd(weights[0], weights[1]), weights[2])
                    weights = tuple(w//divisor for w in weights)
                    options.add((*weights, sum(weights)))
            updates.append((choices, tuple(sorted(options))))
        rows.append(updates)
    return rows


def bellman(value, truth):
    new = []
    for updates in actions(truth):
        four = 0
        for (i, j, k), options in updates:
            x, y, z = value[i], value[j], value[k]
            four += max(ceiling(a*x+b*y+c*z, d) for a, b, c, d in options)
        new.append(ceiling(four, 4))
    return tuple(new)


def terminal(sign):
    return tuple((1+sign*h)*UNIT for h in SCORE)


def bare_score(k):
    return -F(2, 15)+F(14, 15)*F(3, 4)**k-F(4, 5)*F(1, 2)**k


def check_entire_transient():
    counts = 0
    for sign, allowance in ((1, UPPER), (-1, LOWER)):
        value = terminal(sign)
        for k in range(65):
            physical = max(value[INDEX[l, 0, 0, r]] for l, r in product(range(3), repeat=2))
            assert F(physical, UNIT)-1 <= sign*bare_score(k)+allowance
            counts += 9
            if k < 64:
                value = bellman(value, None)
        # All later Bellman iterates stay below this constant. The field transient
        # beyond 64 jumps is bounded in either direction by its absolute tail.
        tail = F(14, 15)*F(3, 4)**64 + F(4, 5)*F(1, 2)**64
        assert F(max(value), UNIT)-1 < -sign*F(2, 15)-tail+allowance
    return counts


@lru_cache(None)
def poisson_upper(time):
    rate = 4*time
    assert 0 <= rate <= 64
    exponential = term = F(1)
    for k in range(1, 257):
        term *= F(rate, k)
        exponential += term
    term = 1 / exponential
    weights = []
    for k in range(193):
        weights.append(ceiling(term.numerator*UNIT, term.denominator))
        term *= F(rate, k+1)
    remainder = term / (1 - F(rate, 194))
    return weights, ceiling(remainder.numerator*UNIT, remainder.denominator)


@lru_cache(None)
def propagate(value, truth, time):
    if not time:
        return value
    weights, tail = poisson_upper(time)
    total = [2*UNIT*tail] * len(value)
    for k, weight in enumerate(weights):
        if k:
            value = bellman(value, truth)
        for i, v in enumerate(value):
            total[i] += weight*v
    return tuple(min(2*UNIT, ceiling(v, UNIT)) for v in total)


def held_upper(sign, truth=None, held=0):
    value = propagate(terminal(sign), truth, held)
    value = propagate(value, None, 16-held)
    return F(max(value), UNIT)-1


def check_recent_opponents():
    any_spoil, any_repair = held_upper(1), held_upper(-1)
    assert any_spoil < -F(1328599, 10**7) and any_repair < F(1339888, 10**7)
    assert 2*(any_spoil+any_repair) < F(226, 100000)
    assert 2*any_repair < F(268, 1000)
    rows = []
    for held, k, required in ((1, 2, F(60, 100000)), (2, 1, F(70, 100000)),
                              (2, 2, F(174, 100000))):
        spoil = held_upper(1, 1, held)
        repair = held_upper(-1, 0, held)
        for d in (4, 6, 8):
            score = d//2*spoil + k*repair + (d//2-k)*any_repair
            assert score < -required
            rows.append((held, k, d, score))
    a = 169000*3500
    for alpha, min_j, work, work_count in ((F(7, 10000), 512, F(268, 1000), 5),
                                            (F(6, 10000), 512, F(268, 1000), 5),
                                            (F(174, 100000), 3, F(226, 100000), 5),
                                            (F(7, 10000), 3, F(0), 0)):
        gap = alpha*min_j-work
        assert a*(F(9, 10)*gap)**2/(2*(8*min_j+work_count)) > 44
        assert (a*gap/10-1)/342 > 300
    return rows


def check_core_rates():
    mu, error = F(1334, 10000), F(6, 10000)
    free_spoil, free_repair = held_upper(1), held_upper(-1)
    assert free_spoil < -mu+error and free_repair < mu+error
    assert 4*(free_spoil+free_repair) < F(452, 100000)
    assert 2*free_repair < F(268, 1000)
    squared = tuple((1+h*h)*UNIT for h in SCORE)
    assert F(max(propagate(squared, None, 16)), UNIT)-1 < F(401, 1000)
    proxy = F(406, 1000)
    assert F(401, 1000)*F(100, 99) < proxy
    strict = (2-F(2, 3))*mu-(8+F(5, 3))*(error+proxy/682)
    assert strict > F(166, 1000)
    results = []
    for min_a, slope, work in ((338000, F(35, 1000), F(27, 100)),
                               (169000*3500, F(7, 1000), F(28, 100))):
        minimum = 3*min_a
        strict_rate = (F(166, 1000)-slope-work/3)/342
        slack = slope-F(452, 100000)
        assert work >= F(268, 1000)
        assert slack/((8+F(5, 3))*proxy) <= F(1, 100)
        overload_rate = slack**2/(2*(8+F(5, 3))*proxy)
        # exp(-rate*X) times the pattern, rounding and probe factors is
        # <= exp(-85)/X. The exponent minus log X increases from here.
        rate = min(strict_rate, overload_rate)
        assert rate*minimum > 85 + F(7, 10)*minimum.bit_length() + 15
        assert strict_rate*minimum > 70+34+15
        assert slope+work/3 <= F(1, 8)
        results.append((min_a, float(rate*minimum)))
    return results


if __name__ == "__main__":
    print("cold transient bounds across jump counts and outer colors", check_entire_transient())
    for held, k, d, score in check_recent_opponents():
        print("hold", held, "aged opposing incidences", k, "degree", d,
              "maximum tied equality score per J", f"{float(score):.9f}")
    print("three-core rate exponents at minimum strengths", check_core_rates())
