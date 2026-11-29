"""Check the private-loss record bound on a complete degree-72 signed parity fixture."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod
from random import Random

from sympy import Poly

from marked_temperature_response_of_native_parity_rows import T, parity_polynomials


def coefficient_certificate(decorated):
    data = parity_polynomials(decorated)
    degree = max(data.good.degree(), data.bad.degree())
    weights = [data.good.nth(i)+data.bad.nth(i)-320*abs(data.good.nth(i)-data.bad.nth(i))
               for i in range(degree+1)]
    # Substitute t=(3+4y)/(4+4y), y>=0, then clear the positive denominator.
    coefficients = []
    for k in range(degree+1):
        value = sum(c*comb(i, j)*3**(i-j)*4**j*comb(degree-i, k-j)*4**(degree-i)
                    for i, c in enumerate(weights) for j in range(max(0, k-degree+i), min(i, k)+1))
        coefficients.append(value)
    assert min(coefficients) > 0
    return degree, min(coefficients)


def binary_ranks_and_histogram():
    # For a fixed third-class variable, keep 72 of the 81 ordered pairs.
    pairs = [[(i, j) for i, j in product(range(9), repeat=2) if (i+j+k) % 9]
             for k in range(9)]
    assert all(len(p) == 72 and len(set(p)) == 72 for p in pairs)
    for side in (0, 1):
        assert set(Counter(p[side] for ps in pairs for p in ps).values()) == {72}
    # Two even whole-class flips fix the first A and B bits without changing any row.
    def translates(side):
        return [tuple(sum(((word >> p[side]) & 1) << pos for pos, p in enumerate(ps)) for ps in pairs)
                for word in range(0, 512, 2)]
    left, right = translates(0), translates(1)
    far_bits = set(Random(7301).sample(range(648), 324))
    far = tuple(sum((k*72+i in far_bits) << i for i in range(72)) for k in range(9))
    minimum = 648
    profiles = Counter()
    for a, b in product(left, right):
        row_words = tuple(x ^ y for x, y in zip(a, b, strict=True))
        counts = [w.bit_count() for w in row_words]
        profiles[tuple(sorted(min(t, 72-t) for t in counts))] += 1
        distance = [(x ^ y).bit_count() for x, y in zip(row_words, far, strict=True)]
        minimum = min(minimum, sum(min(t, 72-t) for t in distance))
    assert 8*minimum > 3*648
    hist = Counter()
    for profile, count in profiles.items():
        layers = Counter({0: count})
        for w in profile:
            updated = Counter()
            for j, multiplicity in layers.items():
                updated[j+w] += multiplicity
                updated[j+72-w] += multiplicity
            layers = updated
        hist.update(layers)
    assert sum(hist.values()) == 1 << 25 and hist[0] == 1
    # Average the exact row-character product over all old words.
    value = F(sum(m*321**(648-w)*319**w for w, m in hist.items()), (1 << 25)*320**648)-1
    assert 0 < value < 1
    return minimum, len(profiles), hist[324], 2*value/(1-value)


def four_checks(decorated):
    data = parity_polynomials(decorated)
    correct, failed = data.good, data.bad
    base = correct.eval(1)
    # A proper connected cubic graph gives one check per vertex and one bit per edge.
    edges = tuple((i, j) for i in range(4) for j in range(i+1, 4))
    sectors = []
    for sign in (0, 1):
        counts = Counter()
        for w in range(64):
            flags = [sum((w >> e) & 1 for e, pair in enumerate(edges) if i in pair) % 2
                     for i in range(4)]
            flags[0] ^= sign
            counts[sum(flags)] += 1
        assert all((k & 1) == sign for k in counts)
        sectors.append(sum((correct**(4-h)*failed**h*m for h, m in counts.items()), Poly(0, T)))
    diff = sectors[0]-sectors[1]
    assert diff == 8*(correct-failed)**4
    first = diff.exquo(Poly((T-1)**16, T))
    difference = F(factorial(16)*first.eval(1), 64*base**4)
    assert difference == F(factorial(16), 1 << 19)
    # Against direct raw enumeration, retain the vector of four received loss counts.
    events = [(0, 0, 0, 0), (1, 1, 1, 1), (1, 2, 3, 4), (4, 2, 8, 6), (2, 5, 0, 3)]
    atoms = 0
    for event, sign in product(events, (0, 1)):
        direct = 0
        for w in range(64):
            e = [sum((w >> j) & 1 for j, pair in enumerate(edges) if i in pair) % 2
                 for i in range(4)]
            e[0] ^= sign
            direct += prod((failed if b else correct).nth(y) for b, y in zip(e, event, strict=True))
        expected = 4*(prod(correct.nth(y)+failed.nth(y) for y in event)
                      + (-1)**sign*prod(correct.nth(y)-failed.nth(y) for y in event))
        assert direct == expected
        atoms += 64
    return difference, atoms


if __name__ == "__main__":
    assert 3**9*5**15 > 2**49
    # Rational upper bounds for e and for the probability of a paired stub endpoint.
    assert F(11, 4)**2*F(72*100, 99)**3 < 1710**2
    assert F(1710, 3200) < F(7, 8) and F(275, 320) < F(7, 8)
    for d in (False, True):
        print("Decorated, interval certificate, first unequal factorial moment and raw atoms:",
              d, coefficient_certificate(d), four_checks(d))
    minimum, profiles, balanced, tv = binary_ranks_and_histogram()
    print("648 rows, minimum of balanced far signing, profiles, balanced codewords, pair TV upper:",
          minimum, profiles, balanced, float(tv))
