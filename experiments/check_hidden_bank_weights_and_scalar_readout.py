"""Indistinguishable genuine trims, repeated question supports and observed-slot scalar rounding."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from identifying_left_queries_from_opposite_folded_banks import ObservedBanks
from reading_folded_correlations_without_parent_maps import from_averages, pair_polynomial, polynomial_value
from two_bank_pauli_prices_for_the_folded_sat_test import bank_score_coefficients


def binomial_bank(law, n):
    (x, p), (y, q) = sorted(law.items())
    return [((x,)*j+(y,)*(n-j), comb(n, j)*p**j*q**(n-j)) for j in range(n+1)]


def star_law(parts):
    out = Counter()
    for mass, p, q in parts:
        for (a, v), (b, w) in product(binomial_bank(p, 15), binomial_bank(q, 15)):
            out[tuple(sorted((a, b)))] += mass*v*w
    return out


def correlation(law, x, y):
    return sum(k*(-1 if h else 1)*(x[a]*y[b]+x[b]*y[a])/2 for (a, b, h), k in law.items())


def true_score(parts, word, *, squared=False):
    return sum(mass/2*sum((correlation(arm, word, word)**2 if squared else abs(correlation(arm, word, word)))
                          for arm in (p, q)) for mass, p, q in parts)


def finite_difference_and_readout():
    first, second = (1, 2, 0), (2, 3, 1)
    third, fourth = (4, 5, 1), (1, 5, 0)
    q = {third: F(2, 5), fourth: F(3, 5)}
    parts = [[], []]
    for t in range(17):
        p = F(1, 2) + F(t-8, 1024)
        parts[t % 2].append((F(comb(16, t), 2**15), {first: p, second: 1-p}, q))
    powers = [sum(mass*bank[first]**16 for mass, bank, _ in part) for part in parts]
    assert powers[0] != powers[1] and all(sum(x[0] for x in part) == 1 for part in parts)
    left, right = map(star_law, parts)
    assert left == right and sum(left.values()) == 1
    identified = ObservedBanks(left).identify(1)
    assert len(identified) == 2 and all(w is None for w, _ in identified.values())
    poly = pair_polynomial(left)
    for signs in product((-1, 1), repeat=5):
        f = dict(enumerate(signs, 1))
        assert polynomial_value(poly, f) == true_score(parts[0], f, squared=True)
    options = ((0, 1), (0, 2), (1, 2))
    rng = Random(31714)
    cases = 0
    for actual, law, good in ((parts[0], left, 0), ([(F(1), parts[0][0][1], q)], None, 1)):
        if law is None:
            law = star_law(actual)
        for _ in range(3):
            means = {a: {x: F(rng.choice((-4, -2, 0, 2, 4)), 4) for x in range(1, 6)} for a in range(3)}
            lin, price, square, lower, mass = from_averages(law, means, options, 1)
            r = max(sum(weight/2*sum(abs(correlation(bank, means[a], means[b])) for bank in (p, q))
                        for weight, p, q in actual) for a, b in options)
            assert mass == good and price >= (r/2 if good else 0)
            assert true_score(actual, lin) >= price
            assert true_score(actual, square) >= lower >= (r/2)**2
            cases += 1
    return len(left), len(identified), len(poly), cases, powers[0]-powers[1]


def repeated_anchors():
    # Each twin pair a_i,b_i occurs with five distinct c_j. Every named site occurs five times.
    k = 7
    clauses = [((0, i), (1, i), (2, (i+t) % k)) for i, t in product(range(k), range(5))]
    sites = set(v for c in clauses for v in c)
    incident = {v: [c for c in clauses if v in c] for v in sites}
    assert {len(c) for c in incident.values()} == {5}
    for i in range(k):
        assert set.intersection(*(set(c) for c in incident[0, i])) == {(0, i), (1, i)}
    u = 3
    d = list(product(range(1, 8), repeat=u))  # All-positive clauses omit exactly 000.
    possibilities = {}
    for indices in product((0, 1), repeat=u):
        fibers = [0]*(2**u)
        for j, point in enumerate(d):
            values = sum(((v >> a) & 1) << i for i, (v, a) in enumerate(zip(point, indices)))
            fibers[values] |= 1 << j
        for table in range(1, 2**(2**u)-1):
            forced = sum(m for j, m in enumerate(fibers) if table >> j & 1)
            possibilities.setdefault(forced, []).append((indices, table))
    comparisons = 0
    for questions in possibilities.values():
        reference, table = questions[0]
        ignored = {i for i in range(u) if all(((table >> j) ^ (table >> (j ^ (1 << i)))) & 1 == 0
                                               for j in range(2**u))}
        expected = {(indices, table) for indices in product((0, 1), repeat=u)
                    if all(a == b or i in ignored for i, (a, b) in enumerate(zip(reference, indices)))}
        assert set(questions) == expected
        comparisons += len(questions)
    # The sign with the larger optional set has strictly fewer fully-flipped collisions at every noise level.
    for u in (1, 3, 16, 32):
        assert 4*7**(u-1) > 3*7**(u-1) and (u < 16 or 2**(u-1) >= 2**15)
    return len(clauses), len(possibilities), comparisons


def thresholds():
    mu = bank_score_coefficients(15, False)[0][0]
    ceilings = F(14, 2**64)
    result = []
    for r, minimum, square in ((280, F(20870, 10**9), F(43556, 10**14)),
                               (896, F(3080177, 10**10), F(94874, 10**12))):
        gain = mu-F(3, 32)-F(15548, 100000)*F(181, 200)**(r//4)-F(1, 2**54)
        assert 2*gain-ceilings/2 > minimum and (2*gain)**2 > square
        result.append((r, float(2*gain-ceilings/2), float((2*gain)**2)))
    return result


if __name__ == "__main__":
    print("Identical fifteen-draw laws, distinct sixteenth moment and two scalar readers", finite_difference_and_readout())
    print("Five-occurrence connected source and equal forced sets for repeated questions", repeated_anchors())
    print("Rational hidden-bank and paired-slot readout thresholds", thresholds())
