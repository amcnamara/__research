"""Exact pilot mixtures, periodic odds, absorption costs and calibrated menu draws."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from check_exact_selection_from_products_of_local_coins import absorb, coin
from rationally_balanced_product_contests import (
    RationalProductMenu, _choose_first, _inverse_binomial, calibrate_ratios,
    rational_product_contest,
)


def cyclic_rounding():
    cases = [(), (F(7, 8),), (F(5), F(3, 20)), (F(3, 4), F(1), F(4, 3))]
    cases.extend(tuple(F(1, 2)**i for i in range(n)) for n in (4, 9, 17))
    cases.extend(tuple(F(23 + i, 7 + (i % 4)) for i in range(n)) for n in (4, 9, 17))
    checked = 0
    for ratios in cases:
        length = len(ratios)
        multipliers = calibrate_ratios(ratios)
        assert prod(multipliers) == 1
        adjusted = [r*w for r, w in zip(ratios, multipliers)]
        total = prod(ratios)
        for start in range(length):
            interval = F(1)
            for size in range(2*length + 1):
                relative = interval**length / total**size
                assert F(1, 4)**length <= relative <= 4**length
                interval *= adjusted[(start + size) % length]
                checked += 1
    return checked


def conditional_toll(ratios, toll):
    """Shoot from the left absorbing endpoint with an unknown first increment."""
    length = len(ratios)
    intercept, slope = F(0), F(1)
    position = (intercept, slope)
    if length == 1:
        center = position
    for j in range(1-length, length):
        i = j % length
        intercept = intercept/ratios[i] - toll[i]*(1 + 1/ratios[i])
        slope /= ratios[i]
        position = (position[0] + intercept, position[1] + slope)
        if j == -1:
            center = position
    return center[0] - center[1]*position[0]/position[1]


def pilot_mixture(left, right):
    length = len(left)
    probabilities = left + right
    laws = [[comb(length, k)*p**k*(1-p)**(length-k) for k in range(length+1)]
            for p in probabilities]
    mass = mean_steps = mean_tosses = F(0)
    cases = 0
    answer = prod(left) / (prod(left) + prod(right))
    for counts in product(range(length+1), repeat=2*length):
        probability = prod(law[k] for law, k in zip(laws, counts))
        estimates = [F(1 + counts[i], 1 + counts[length+i]) for i in range(length)]
        weights = calibrate_ratios(estimates)
        odds = [w*p/q for w, p, q in zip(weights, left, right)]
        tosses = [(1+w)/(w*p+q) for w, p, q in zip(weights, left, right)]
        assert prod(weights) == 1 and prod(odds) == prod(left)/prod(right)
        assert absorb(odds) == answer
        steps = absorb(odds, time=True)
        assert conditional_toll(odds, [F(1)]*length) == steps
        actual = conditional_toll(odds, tosses)
        assert steps <= actual <= steps/min(probabilities)
        mass += probability
        mean_steps += probability*steps
        mean_tosses += probability*actual
        cases += 1
    assert mass == 1
    # One interval and its extension per ordered summand in the reflected recurrence.
    c = min(probabilities)
    factor = max((length + 1/c)/(length+2), F(length+2, length+1))
    bound = 16*length**2 * factor**(2*length)
    assert mean_steps <= bound and mean_tosses <= bound/c
    return cases, mean_steps, mean_tosses + 2*length**2


class PrefixBits:
    def __init__(self, value, count):
        self.value = value
        self.remaining = count

    def getrandbits(self, size):
        assert size == 1
        if not self.remaining:
            raise EOFError
        self.remaining -= 1
        return (self.value >> self.remaining) & 1


def side_choices():
    checked = 0
    for numerator, denominator in product(range(1, 10), repeat=2):
        odds = F(numerator, denominator)
        threshold = odds/(1+odds)
        parts = 256
        for k in range(parts):
            try:
                wins = _choose_first(odds, PrefixBits(k, 8))
            except EOFError:
                assert F(k, parts) < threshold < F(k+1, parts)
            else:
                assert (F(k+1, parts) <= threshold if wins else F(k, parts) >= threshold)
            checked += 1
    return checked


def inverse_binomial_controls():
    def mass(r, t, p):
        return comb(t-1, r-1)*p**r*(1-p)**(t-r) if t >= r else F(0)

    identities = 0
    for p in (F(1), F(2, 3), F(1, 19), F(1, 2**93)):
        for r in (2, 3, 8):
            for t in range(r, r+24):
                # Summing these identities yields both required first moments.
                probability = mass(r, t, p)
                assert F(r-1, t-1)*probability == p*mass(r-1, t-1, p)
                assert (t-r)*probability == (r*(1-p)/p)*mass(r+1, t, p)
                identities += 2

    class Side:
        def __init__(self, bit):
            self.bit = bit

        def getrandbits(self, size):
            assert size == 1
            return self.bit

    tape = iter((False, True, False, False, True))
    assert _inverse_binomial(lambda _: next(tape), 2, Side(0)) == F(1, 4)
    clocks = 0
    for side in (0, 1):
        for deadline in range(11):
            calls = []

            def recorded(name, bits):
                tape = iter(bits)

                def toss(_rng):
                    calls.append(name)
                    return next(tape)
                return toss

            left = recorded("left", (False, True, False, False, True, True))
            right = recorded("right", (True, False, True, True))
            result = rational_product_contest([left], [right], Side(side),
                                              inverse_binomial=True, deadline=deadline)
            assert result is (None if deadline < 9 else side == 0)
            assert calls == (["left"]*5 + ["right"]*3 + ["right" if side else "left"])[:deadline]
            clocks += 1
    assert rational_product_contest([], [], Side(1), inverse_binomial=True, deadline=0)

    rare = F(1, 2**93)
    for right in ((F(1), F(1), rare), (F(1), F(1), F(1))):
        left = (rare, F(1), F(1))
        measured = [a/b for a, b in zip(left, right)]
        weights = calibrate_ratios(measured)
        odds = [w*r for w, r in zip(weights, measured)]
        costs = [(1+w)/(w*a+b) for w, a, b in zip(weights, left, right)]
        assert absorb(odds) == prod(left)/(prod(left)+prod(right))
        assert conditional_toll(odds, costs) <= 16*len(left)*sum(1/min(a,b)
                                                               for a,b in zip(left, right))
    return identities, clocks


def live_draws(inverse_binomial):
    rng = Random(120719 + inverse_binomial)
    rows = ((F(1, 2), F(3, 5)), (F(4, 5), F(1, 4)), (F(3, 4), F(2, 3)))
    menu = RationalProductMenu([[coin(p) for p in row] for row in rows],
                               inverse_binomial=inverse_binomial)
    counts = [0]*len(rows)
    for _ in range(10000):
        counts[menu.draw(rng)] += 1
    weights = [prod(row) for row in rows]
    assert all(abs(F(n, sum(counts))-w/sum(weights)) < F(1, 50)
               for n, w in zip(counts, weights))
    assert RationalProductMenu([[]]).draw(rng) == 0
    ones = [0]

    def certain(_rng):
        ones[0] += 1
        return True

    class FirstSide:
        @staticmethod
        def getrandbits(size):
            assert size == 1
            return 0

    assert rational_product_contest([certain]*13, [certain]*13, FirstSide(),
                                    inverse_binomial=inverse_binomial)
    assert ones[0] == 2*13*(13 + inverse_binomial) + 13
    return counts


if __name__ == "__main__":
    print("cyclic intervals and rational side prefixes", cyclic_rounding(), side_choices())
    cases = (((F(1, 4),), (F(2, 3),)),
             ((F(1, 3), F(3, 4)), (F(2, 3), F(3, 8))),
             ((F(1, 4), F(2, 3), F(7, 8)), (F(5, 6), F(3, 7), F(1, 3))))
    for left, right in cases:
        count, steps, toll = pilot_mixture(left, right)
        print("length, pilot outcomes, mean moves, mean total input tosses",
              len(left), count, float(steps), float(toll))
    print("inverse-binomial moment identities and total-toss deadlines",
          inverse_binomial_controls())
    print("live three-way menu draws (fixed, inverse-binomial)",
          live_draws(False), live_draws(True))
