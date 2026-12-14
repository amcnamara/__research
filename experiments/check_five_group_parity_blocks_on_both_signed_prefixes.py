"""Neutral block laws and actual XOR chains under the guarded projection.

The small literal tapes check names and gate definitions. They have no
expansion claim. The Gram comparison is on ten binary letter predicates.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, lcm, prod

import numpy as np

from check_binary_pin_degree_on_a_fixed_prime_thirteen_host import Tape
from fixed_prime_rows_for_an_arbitrary_public_sat_input import grouped_word


def verify_law(p, sign, law):
    n = len(p)
    assert len(law) == 1 << (n-1)
    assert sum(law.values()) == 1 and min(law.values()) > 0
    assert all(x.bit_count() % 2 == sign for x in law)
    for i in range(n):
        for j in range(i):
            for a, b in product(range(2), repeat=2):
                mass = sum(v for x, v in law.items() if
                           (x >> i & 1, x >> j & 1) == (a, b))
                assert mass == (p[i] if a else 1-p[i]) * (p[j] if b else 1-p[j])


def five(sign):
    p = F(14, 29)
    weights = {}
    for j in range(sign, 6, 2):
        a, b = [v for v in range(sign, 6, 2) if v != j]
        weights[j] = (20*p*p + 5*(1-a-b)*p + a*b) / ((j-a)*(j-b))
    law = {x: weights[x.bit_count()] / comb(5, x.bit_count())
           for x in range(32) if x.bit_count() % 2 == sign}
    verify_law([p]*5, sign, law)
    print('five predicates, parity and scaled cardinality probabilities',
          sign, [int(6728*x) for x in weights.values()])
    return law


def solve(matrix):
    rows = [list(map(F, r)) for r in matrix]
    for i in range(len(rows)):
        pivot = rows[i][i]
        rows[i] = [v/pivot for v in rows[i]]
        for j, row in enumerate(rows):
            if i != j and row[i]:
                rows[j] = [a-row[i]*b for a, b in zip(row, rows[i])]
    return [v[-1] for v in rows]


def tilted(ones, parity):
    # Unnormalized centered products form the same low-order basis.
    n = len(ones)
    basis = [v for v in range(1 << n) if v.bit_count() <= 2]
    values = {}
    prior = {}
    for x in range(1 << n):
        if x.bit_count() % 2 != parity:
            continue
        prior[x] = 2*prod(m if x >> i & 1 else 29-m for i, m in enumerate(ones))
        values[x] = [prod(29*(x >> i & 1)-m for i, m in enumerate(ones) if s >> i & 1)
                     for s in basis]
    matrix = [[sum(prior[x]*v[i]*v[j] for x, v in values.items()) for j in range(len(basis))]
              + [(i == 0)*29**n] for i in range(len(basis))]
    coef = solve(matrix)
    law = {x: prior[x]*sum(a*b for a, b in zip(coef, v))/29**n for x, v in values.items()}
    verify_law([F(m, 29) for m in ones], parity, law)
    print('unequal subsets, parity, positive words, minimum/prior',
          parity, len(law), float(min(law[x]*29**n/(prior[x]//2) for x in prior)))


def gram(laws, labels):
    # Two fixed blocks. The last spin is the parity of the two answers.
    law = {x | y << 5: a*b for x, a in laws[labels[0]].items()
           for y, b in laws[labels[1]].items()}
    den = lcm(*(p.denominator for p in law.values()))
    weights = np.array([int(den*p) for p in law.values()], dtype=np.int64)
    assert sum(map(int, weights)) == den < 2**62
    chi = np.array([[1-2*((s & x).bit_count() & 1) for s in range(1024)]
                    for x in law], dtype=np.int64)
    mu = weights @ chi
    T = {0} | {1 << i for i in range(10)} | {(1 << i)-1 for i in range(2, 11)}
    twice = sorted({x ^ y for x in T for y in T})
    rows = chi[:, twice]
    matrix = (rows.T * weights) @ rows
    assert np.array_equal(matrix, mu[np.bitwise_xor.outer(twice, twice)])
    for i in range(1, 10):
        left, right, out = (1 << i)-1, 1 << i, (1 << (i+1))-1
        assert np.array_equal(chi[:, left]*chi[:, right], chi[:, out])
        assert all(mu[x ^ out] == mu[x ^ left ^ right] for x in range(1024))
    assert np.array_equal(mu, (-1)**sum(labels)*mu[np.arange(1024)^1023])
    assert all(29*int(mu[1 << i]) == den for i in range(10))
    assert all(841*int(mu[(1 << i)+(1 << j)]) == den for i in range(10) for j in range(i))
    print('two block signs, words, Gram size, denominator', labels, len(law), len(matrix), den)


def prefixes(bad):
    # Same two native seeded tapes as check_separated_pivots_after_binary_cuts.
    terms = list(product((-1, 1), repeat=3))
    if not bad:
        terms.pop()
    m = 7+len(terms)
    image = {1: 1, 2: -1, 3: -1, 4: -1, 5: 5, 6: 6, 7: 7}
    image.update({j: -5*a for j, (a, b, c) in enumerate(terms, 8)})
    tape = Tape(m, 1729+bad, image)
    source = grouped_word(m, {i: i for i in range(1, m+1)})
    inputs = []
    count = 8*comb(m-1, 2)
    for bit in (5, 6, 7):
        cells = [int(tape.cell[i, (w+1) % 13]) for i, w in enumerate(tape.w) if source[i] == bit]
        assert len(cells) == count and all(tape.on[c] == bit for c in cells)
        assert all(tape.off[c] == -1 for c in cells)
        inputs.extend(cells[:-1])
    assert len({abs(i) for i in inputs}) == len(inputs)
    start = 1081*comb(m, 3)+4
    assert max(map(abs, inputs)) < start
    # Four clauses remove the four odd corners of the triple, on signed names.
    gates = []
    old = inputs[0]
    for name, out in zip(inputs[1:], range(start, start+len(inputs)-1), strict=True):
        gates.append([tuple((-u if t else u) for u, t in zip((old, name, out), xyz))
                      for xyz in product((0, 1), repeat=3) if sum(xyz) & 1])
        old = out
    answers = [0, 0]
    for z in range(8):
        def read(wire):
            f = int(tape.on[wire])
            return (z >> (abs(f)-5) & 1) ^ (f < 0)
        data = {abs(wire): read(abs(wire)) for wire in inputs}
        value = read(inputs[0])
        for k, gate in enumerate(gates):
            value ^= read(inputs[1+k])
            for candidate in (0, 1):
                data[start+k] = candidate
                sat = all(any(data[abs(lit)] == (lit > 0) for lit in clause) for clause in gate)
                assert sat == (candidate == value)
            data[start+k] = value
        assert value == z.bit_count() % 2
        answers[value] += 1
    assert answers == [4, 4]
    print('blocked core, named bits, prefix gates, gate clauses, projection fibers',
          bad, len(inputs), len(gates), 4*len(gates), answers)


if __name__ == '__main__':
    assert 768*7*27**254 < 29**254
    assert 180*256 < 2**16
    assert F(5, 29) < 1  # Single-indicator five-site odd control.
    laws = [five(s) for s in range(2)]
    for s in (0, 1):
        tilted([3, 26, 12, 8, 14, 16, 19, 23, 13], s)
    for labels in product(range(2), repeat=2):
        gram(laws, labels)
    for bad in (False, True):
        prefixes(bad)
