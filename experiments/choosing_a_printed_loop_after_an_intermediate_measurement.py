"""Classical feedback during a signed reply, with exact Bell weights.

The first measurement happens before the seed-dependent qubit is sent.
The dummy branches share a receiver marginal, including on each spectral
component. We also check the invalid noncausal construction.
"""

from fractions import Fraction as F
from itertools import product

from reading_a_signed_loop_from_one_of_three_states import Y, instances

TWO = range(2)
FOUR = range(4)


def pauli(y, q):
    # The label with flip bit 1 is isolated. Alternate its identity.
    return ((2, 0, 1), (0, 1, 2))[q][y]


def born(y, q, bell, start, filters):
    # Pauli acts on sender half. K_q on receiver half. Bell outcome
    # vectors have amplitudes 1/sqrt(2) and +/-1/sqrt(2).
    code = pauli(y, q)
    if (code ^ bell) & 2:
        return F(0)
    phase = (-1)**(code ^ bell)
    return (start[0]*filters[q][0] + phase*start[1]*filters[q][1])**2 / 2


def control(signs, start, filters):
    assert sum(z*z for z in start) == 1
    assert all(sum(f[i]**2 for f in filters) == 1 for i in TWO)
    # Completeness and actual normalization on every input, including
    # either Schmidt sector. The dummy states do depend on q.
    for p in (start, (F(1), F(0)), (F(0), F(1))):
        for y in Y:
            assert sum(born(y, q, a, p, filters)
                       for q, a in product(TWO, FOUR)) == 1
    result = [F(0)] * 3
    for q, a in product(TWO, FOUR):
        guess = next(y for y in Y if pauli(y, q) == min(a, 2))
        if signs[guess] > 0:
            for y in Y:
                result[y] += signs[y] * born(y, q, a, start, filters) / 2
    return result


def main():
    frozen = ((F(1), F(1)), (F(0), F(0)))
    measured = ((F(3, 5), F(4, 5)), (F(4, 5), F(3, 5)))
    spectra = [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))]
    signs = tuple(instances())
    assert sorted(signs) == list(product((-1, 1), repeat=3))
    for start, filters in product(spectra, (frozen, measured)):
        series = [control(s, start, filters) for s in signs]
        scores = tuple(sum(a[y] for a in series) / len(signs) for y in Y)
        col = start[0] * start[1] * sum(x*y for x, y in filters)
        assert sum(scores) / 3 == (1+col) / 6
        print("input", *start, "feedback", filters == measured,
              "actual", *(F(1, 2)+x for x in scores),
              "gap", sum(scores)/3, flush=True)
    # Maximally entangled inputs, uniform (positive) weights 1/2.
    # Bell amplitudes can now be handled with a common factor of 1/2.
    for y, a in product(Y, FOUR):
        code = pauli(y, 0)
        prob = F(0) if (code ^ a) & 2 else F((1+(-1)**(code ^ a))**2, 4)
        assert prob == (code == a)
    assert all(sum(v[y] > 0 for v in signs) == 4 for y in Y)
    # One fixed input bit. If its earlier state already records the
    # later question q, the two diagonal effects overcount by a factor 2.
    invalid = [[1, 0], [0, 1]]
    valid = [[F(1, 2)] * 2] * 2
    totals = [sum(d[q][q] for q in TWO) for d in (invalid, valid)]
    assert totals == [2, 1]
    print("Bell gap 1/4, mass", *totals)


if __name__ == "__main__":
    main()
