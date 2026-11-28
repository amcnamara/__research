"""Certified four-trit heat-bath propagation for a private row on the cold ring."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil, factorial

from interior_selector_marginal import A, private
from native_loss_after_pin_reversal import exponent
from selector_votes_after_pin_reversal import work_false


STATES = tuple(product(range(3), repeat=4))
INDEX = {word: i for i, word in enumerate(STATES)}
SCORE = tuple(exponent(u, v) for _, u, v, _ in STATES)
SCALE = 2**64
FIELD = (1, 2, 2)
EPS = 1 - F(A, A + 1)**2
FALSE_BENEFIT = F(340, 2559)
TRUE_PRICE = F(343, 2560)
GAIN = (TRUE_PRICE + FALSE_BENEFIT) / 2
INERTIA = (TRUE_PRICE - FALSE_BENEFIT) / 2


def atom(state, truth, shifts):
    left, u, v, right = state
    return (FIELD[u] * (A + (u == truth*v))
            * (A + ((left-u) % 3 == shifts[0]))
            * (A + ((v-right) % 3 == shifts[1])))


def stationary(truth, shifts):
    weights = [atom(state, truth, shifts) for state in STATES]
    return [F(weight, sum(weights)) for weight in weights]


def floor_scaled(value):
    return value.numerator * SCALE // value.denominator


@lru_cache(None)
def kernel(truth, shifts):
    """Lower fixed-point entries of the uniform single-site update."""
    rows = []
    for word in STATES:
        probs = {}
        for site in range(4):
            choices = [word[:site] + (digit,) + word[site+1:] for digit in range(3)]
            weights = [atom(choice, truth, shifts) for choice in choices]
            for choice, weight in zip(choices, weights):
                idx = INDEX[choice]
                probs[idx] = probs.get(idx, 0) + F(weight, 4 * sum(weights))
        assert sum(probs.values()) == 1
        rows.append(tuple((idx, floor_scaled(p)) for idx, p in probs.items()))
    return tuple(rows)


def poisson_lower(x):
    """All entries underbound the corresponding Poisson masses when 0<=x<=1."""
    assert 0 <= x <= 1
    term = total = F(1)
    for k in range(1, 34):
        term *= -x / k
        total += term
    weights = [floor_scaled(total)]
    for k in range(1, 25):
        total *= x / k
        weights.append(floor_scaled(total))
    return weights


def propagate(mass, truth, shifts, duration):
    assert duration >= 0
    if not duration:
        return mass
    blocks = ceil(4 * duration)
    coefficients = poisson_lower(4 * duration / blocks)
    transition = kernel(truth, shifts)
    for _ in range(blocks):
        power = mass
        sums = [coefficient * coefficients[0] for coefficient in power]
        for weight in coefficients[1:]:
            if not weight:
                break
            next_mass = [0] * len(STATES)
            for value, row in zip(power, transition):
                for idx, p in row:
                    next_mass[idx] += value*p
            power = [value // SCALE for value in next_mass]
            for i, value in enumerate(power):
                sums[i] += weight*value
        mass = [value // SCALE for value in sums]
    return mass


def score_interval(program, shifts=(0, 0), initial_truth=None):
    """Expectation enclosure; absent initial_truth starts all four spins at zero."""
    if initial_truth is None:
        mass = [SCALE] + [0] * (len(STATES)-1)
    else:
        mass = [floor_scaled(p) for p in stationary(initial_truth, shifts)]
    for truth, duration in program:
        mass = propagate(mass, truth, shifts, duration)
    missing = SCALE - sum(mass)
    assert missing >= 0
    estimate = sum(value*h for value, h in zip(mass, SCORE))
    return F(estimate-missing, SCALE), F(estimate+missing, SCALE)


def check_tables():
    entries = 0
    for truth, a, b in product(range(2), range(3), range(3)):
        shifts = (a, b)
        law = stationary(truth, shifts)
        table = private(truth)
        total = sum(map(sum, table))
        for u, v in product(range(3), repeat=2):
            marginal = sum(p for word, p in zip(STATES, law) if word[1:3] == (u, v))
            assert marginal == F(table[u][v], total)
            entries += 1
        expected = -TRUE_PRICE if truth else -FALSE_BENEFIT
        assert sum(value*h for value, h in zip(law, SCORE)) == expected
        # Check every four-trit atom against each microscopic single-site kernel.
        for word, p in zip(STATES, law):
            for site in range(4):
                group = [INDEX[word[:site] + (i,) + word[site+1:]] for i in range(3)]
                weights = [atom(STATES[i], truth, shifts) for i in group]
                full_p = sum(law[i] for i in group)
                assert p == full_p * F(weights[word[site]], sum(weights))
                entries += 1
    return entries


def check_constants():
    # Alternating upper bound on exp(-x) via a lower bound on exp(x).
    x = 16*(1-2*EPS)
    transient = 1 / sum(x**i / factorial(i) for i in range(36))
    assert 4*(EPS**2/(1-EPS) + transient) < F(7, 50000)
    m = 12*169000*3500
    assert F(m, 2)*F(3, 10000)**2 > 319
    assert F(m, 2)*F(1, 10000)**2 > F(354, 10)
    assert F(m, 342)*(F(1, 2000)-F(7, 50000)-F(3, 10000)-F(1, m)) > 1200
    assert F(m, 342)*(F(1, 4000)-F(7, 50000)-F(1, 10000)-F(1, m)) > 200
    assert INERTIA == F(7337, 13102080)
    assert GAIN/133 - INERTIA > F(1, 4000)
    assert 2*GAIN/1024 - INERTIA < -F(1, 4000)
    assert 4*4096*(INERTIA-F(24, 100000)) > F(51, 10)
    checks = 0
    for d, role, raw, gate, reward in product((4, 6, 8), ("pin", "clause", "unused"),
                                              range(2), range(2), range(2)):
        for neighbors in product(range(2), repeat=d):
            if sum(neighbors)*2 != d:
                continue
            for t in range(2):
                old = work_false(t, role, raw, gate, reward)
                new = work_false(1-t, role, raw, gate, reward)
                repairs, spoils = len(old-new), len(new-old)
                assert abs(repairs-spoils) <= 2 and repairs+spoils <= 5
                for j in (3, 128//d, 256, 4096):
                    r, s = d*j//2 + repairs, d*j//2 + spoils
                    mean = (r*FALSE_BENEFIT - s*TRUE_PRICE) / (r+s)
                    assert mean == GAIN*F(r-s, r+s)-INERTIA
                    if r <= s or j >= 256:
                        assert mean < -F(1, 4000)
                    elif d*j <= 128:
                        assert mean > F(1, 4000)
                    checks += 1
    return checks


def check_programs():
    # Each current truth has the opposite stationary initial table.
    # The reference takes the same central control and rates as the printed ring.
    results = []
    for s in (F(0), F(1, 50), F(1, 8), F(1, 4), F(1, 2), F(1), F(2), F(16)):
        lo1, hi1 = score_interval([(1, s)], initial_truth=0)
        lo0, hi0 = score_interval([(0, s)], initial_truth=1)
        lo, hi = (lo1-hi0)/2, (hi1-lo0)/2
        assert hi-lo < F(1, 10**12)
        results.append((s, lo, hi))
    assert results[0][1] <= INERTIA <= results[0][2]
    assert results[1][1] > F(1, 2000)
    assert results[-1][2] < -F(1, 2000)
    # A uniform interval, including arbitrarily timed adaptive recent center rings.
    # Only the two inner updates affect H; |L H| <= 4.
    start0, start1 = (stationary(c, (0, 0)) for c in (0, 1))
    l1 = sum(abs(p-q) for p, q in zip(start0, start1))
    assert l1 == F(1109, 818880)
    for j in range(17):
        s = F(j, 128)
        lo1, _ = score_interval([(1, s)], initial_truth=0)
        _, hi0 = score_interval([(0, s)], initial_truth=1)
        assert (lo1-hi0)/2 - 4*l1/128 > F(3, 10000)
    # Cold start, a demand, and successive switches; compare independent splitting.
    for shifts in ((0, 0), (1, 0), (0, 1)):
        s = F(3, 5)
        whole = score_interval([(1, s), (0, s/2), (1, s)], shifts)
        split = score_interval([(1, s/3)]*3 + [(0, s/2)] + [(1, s/3)]*3, shifts)
        assert max(whole[0], split[0]) <= min(whole[1], split[1])
        assert max(hi-lo for lo, hi in (whole, split)) < F(1, 10**12)
    return results


if __name__ == "__main__":
    print("literal stationary and microscopic conditional entries", check_tables())
    print("held tied literal votes", check_constants())
    for duration, low, high in check_programs():
        print("time since reversal", str(duration), "flip score", f"{float((low+high)/2):.12f}")
