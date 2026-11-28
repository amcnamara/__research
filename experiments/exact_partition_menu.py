"""Sample the optimal product menu for a fixed partition using iid tilted words.

draw_q() supplies independent words of law q proportional to p**(2/3).
bin_of(word) identifies the word's bin, and randrange(n) returns an independent
uniform integer in range(n). Both returned words use the left orientation
coordinates. Complement the second for an opposed matching.
"""

from fractions import Fraction
from itertools import product
from math import comb


def draw_pair(draw_q, bin_of, randrange):
    """Return two independent conditional words from a bin of weight q(B)**1.5."""
    while True:
        first = draw_q()
        label = bin_of(first)
        misses = 0
        while True:
            second = draw_q()
            if bin_of(second) == label:
                return first, second
            misses += 1
            if randrange(2 * misses) == 0:
                break


def check_survival(terms):
    # Given j misses, these are the chances of reaching the next probe.
    coefficients = [Fraction(1)]
    for j in range(1, terms + 1):
        coefficients.append(coefficients[-1] * Fraction(2*j - 1, 2*j))
        assert coefficients[j] == Fraction(comb(2*j, j), 4**j)

    # Squaring the generating series gives 1/(1-z). Thus at z=1-b
    # the mean probe count is 1/sqrt(b), and its hit probability is sqrt(b).
    for j in range(terms + 1):
        assert sum(coefficients[k] * coefficients[j-k] for k in range(j+1)) == 1
    return terms + 1


def check_partition(bin_roots):
    # Pythagorean pairs split each bin into two nonuniform orientation words.
    assert sum(root**2 for root in bin_roots) == 1
    splits = [(3, 4, 5), (5, 12, 13), (8, 15, 17)]
    roots = []
    for i, root in enumerate(bin_roots):
        a, b, c = splits[i % len(splits)]
        roots.extend((root * a / c, root * b / c))
    q = [root**2 for root in roots]
    normalizer = sum(root**3 for root in roots)
    p = [root**3 / normalizer for root in roots]

    hit_rate = sum(root**3 for root in bin_roots)
    work_one_trial = 1 + sum(mass / bin_roots[i//2] for i, mass in enumerate(q))
    expected_calls = work_one_trial / hit_rate
    bins = len(bin_roots)
    excess = max(0, expected_calls - bins)
    assert excess**2 <= bins  # expected_calls <= R + sqrt(R)
    if len(set(bin_roots)) == 1:
        assert excess**2 == bins

    cost = total = Fraction()
    for i, j in product(range(len(q)), repeat=2):
        block = i//2
        matched = block == j//2
        root = bin_roots[block]
        mass = root**2
        # First-word probability times the terminal hit-word probability,
        # summed over surviving misses. Normalize over accepted trials.
        emitted = q[i] * q[j] / (root * hit_rate) if matched else 0
        joint_weight = root**3 / hit_rate if matched else 0
        assert emitted == joint_weight * (q[i] / mass) * (q[j] / mass)
        total += emitted
        if i == j:
            cost += p[i]**2 / emitted
    assert total == 1
    assert cost == (hit_rate / normalizer)**2  # fixed-partition optimum
    return len(q)**2


def check_entry_point():
    # Force a restart at each of eight different depths, then accept two
    # distinct words in the second bin after zero through eight more misses.
    cases = 0
    for abort_at, survive in product(range(1, 9), range(9)):
        words = iter([0] + [2] * abort_at + [3] + [0] * survive + [2])
        stops = iter([(2*j, int(j != abort_at)) for j in range(1, abort_at+1)]
                     + [(2*j, 1) for j in range(1, survive+1)])

        def randrange(stop):
            expected, choice = next(stops)
            assert stop == expected
            return choice

        assert draw_pair(words.__next__, lambda word: word//2, randrange) == (3, 2)
        assert next(words, None) is None and next(stops, None) is None
        cases += 1
    return cases


if __name__ == "__main__":
    rational = Fraction
    menus = [
        (rational(1),),
        (rational(3, 5), rational(4, 5)),
        (rational(1, 3), rational(2, 3), rational(2, 3)),
        (rational(9, 25), rational(12, 25), rational(4, 5)),
        (rational(1, 2),) * 4,
        (rational(1, 3),) * 9,
    ]
    print("Survival coefficients checked:", check_survival(80))
    print("Pair probabilities checked:", sum(check_partition(menu) for menu in menus))
    print("Scripted sampler paths checked:", check_entry_point())
