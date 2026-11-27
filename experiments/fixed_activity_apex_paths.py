"""Fixed-activity apex transfer, a compensated probe, and forest rejection."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def transfer(length, activity, same):
    high, low = (1 + activity)**length, (1 - activity)**length
    return (high + (low if same else -low)) // 2


def path_law_control():
    cases = 0
    for activity, length in product((2, 3, 5), range(1, 10)):
        for end in (0, 1):
            counts = Counter()
            for inside in product(range(2), repeat=length-1):
                word = (0, *inside, end)
                counts[sum(x != y for x, y in zip(word, word[1:]))] += 1
            weighted = sum(n * activity**c for c, n in counts.items())
            assert weighted == transfer(length, activity, not end)
            assert max(counts) == length - (end != length % 2)
            cases += 1
    return cases


def probe_control():
    # Two short edges and a long path, enumerated jointly including the marked site.
    tested = 0
    for length in (3, 5, 7, 9):
        for end in (0, 1):
            sums, scores = [0, 0], []
            for mark in (0, 1):
                for inside in product(range(2), repeat=length-1):
                    word = (0, *inside, end)
                    score = mark + (mark != end) + sum(a != b for a, b in zip(word, word[1:]))
                    sums[mark] += 2**score
                    scores.append(score)
            assert max(scores) == length+1
            assert sum(sums) == (4 if end else 5)*transfer(length, 2, not end)
            assert Fraction(sums[0], sum(sums)) == (Fraction(1, 2) if end else Fraction(1, 5))
            tested += 1
    return tested


def forest_control():
    # Three retained forest chains plus two omitted chains, with mixed parities.
    tree = ((0, 1, 3), (1, 2, 2), (1, 3, 4))
    omitted = ((2, 3, 3), (0, 3, 4))
    maxima = [max(transfer(length, 2, eq) for eq in (False, True)) for _, _, length in omitted]
    minima = [min(transfer(length, 2, eq) for eq in (False, True)) for _, _, length in omitted]
    physical = []
    next_bit = 4
    for left, right, length in tree + omitted:
        path = (left, *range(next_bit, next_bit+length-1), right)
        next_bit += length-1
        physical.extend(zip(path,path[1:]))
    actual = Counter()
    for values in product(range(2), repeat=next_bit-1):
        bits = (0, *values)
        actual[bits[:4]] += 2**sum(bits[i] != bits[j] for i,j in physical)
    proposal_mass = 0
    for bits, weight in actual.items():
        mass = prod(transfer(l, 2, bits[i] == bits[j]) for i, j, l in tree)
        extra = prod(transfer(l, 2, bits[i] == bits[j]) for i, j, l in omitted)
        acceptance = Fraction(extra, prod(maxima))
        assert mass*acceptance == Fraction(weight, prod(maxima))
        proposal_mass += mass
    success = Fraction(sum(actual.values()), proposal_mass*prod(maxima))
    assert Fraction(prod(minima), prod(maxima)) <= success <= 1
    return next_bit, success


def amplified_control():
    # Sites 2,3,4,5 form a unique scalar pin. Site 2 is true and 3,4,5 false.
    # Guard 0 and its complement 1 share a proper row with that zero.
    common = ((2, 3, 4), (2, 4, 5), (2, 5, 3), (0, 1, 3))
    for rows, expected in [(common, True), (common+((0, 2, 3),), False)]:
        length, copies = 3, (18+8)*27
        same, diff = (transfer(length, 2, eq) for eq in (True, False))
        masses, reporter_zero, optima = 0, 0, Counter()

        def cut_value(row):
            colors = (0, *(1-bit for bit in row))
            return sum(a != b for j,a in enumerate(colors) for b in colors[j+1:])

        def row_mass(cuts):
            return diff**(copies*cuts) * same**(copies*(6-cuts))

        # Six actual private exact-one rows (complement, fresh, fresh), summed here.
        private_mass = [sum(row_mass(cut_value((bit, x, y))) for x,y in product(range(2), repeat=2))
                        for bit in (0,1)]
        for bits in product(range(2), repeat=6):
            cuts = [cut_value([bits[i] for i in row]) for row in rows]
            if all(c == 4 for c in cuts):
                optima[bits[0]] += (1 if bits[1] else 2)**6
            bulk = prod(row_mass(c) for c in cuts) * private_mass[bits[1]]**6
            if bits[0]:
                masses += 5*bulk*same
                reporter_zero += bulk*same
            else:
                masses += 4*bulk*diff
                reporter_zero += 2*bulk*diff
        assert optima == ({0: 1, 1: 64} if expected else {0: 1})
        prob = Fraction(reporter_zero, masses)
        if expected:
            assert prob < Fraction(215, 1000)
        else:
            assert prob > Fraction(490, 1000)
    return 2


if __name__ == '__main__':
    print('enumerated path endpoint tables', path_law_control())
    print('compensated probe sectors', probe_control())
    print('physical sites and exact forest-rejection acceptance', forest_control())
    print('amplified guarded sector controls', amplified_control())
