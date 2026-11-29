"""Exact integer Fourier counts and conditional NO certificates in three fields."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_full_support_on_regular_column_directions import bound_controls, dual_lines
from listing_live_walsh_modes_of_a_signed_pfaffian import ADD, MUL, NEG


def arithmetic(q):
    if q == 9:
        return ADD, MUL, NEG
    return ([[ (a+b) % q for b in range(q)] for a in range(q)],
            [[ (a*b) % q for b in range(q)] for a in range(q)],
            [(-a) % q for a in range(q)])


def check_matrix(q, columns, forbidden):
    add, mul, neg = arithmetic(q)
    m, r = len(columns), len(columns[0])

    def dot(a, b):
        total = 0
        for x,y in zip(a,b):
            total = add[total][mul[x][y]]
        return total

    rows = list(zip(*columns))
    offset = tuple(dot(row, forbidden) for row in rows)
    # Direct convolution uses the original letters and forbidden values.
    counts = {(0,)*r: 1}
    for column, banned in zip(columns, forbidden):
        result = Counter()
        for state, ways in counts.items():
            for letter in range(q):
                if letter != banned:
                    end = tuple(add[a][mul[letter][b]] for a,b in zip(state, column))
                    result[end] += ways
        counts = result
    weights = [(a, sum(dot(a,v) != 0 for v in columns)) for a in dual_lines(r,q)]
    assert min(w for _,w in weights) > 0
    short_but_feasible = rejected = comparisons = 0
    for target in product(range(q), repeat=r):
        b = tuple(add[x][neg[y]] for x,y in zip(target, offset))
        threshold = 2*q**(r-1)-1 if any(b) else q**r-1
        total = (q-1)**m
        certs = []
        for a,w in weights:
            perpendicular = dot(a,b) == 0
            coefficient = (q-1 if perpendicular else -1) * (-1)**w
            total += coefficient * (q-1)**(m-w)
            if coefficient < 0 and (q-1)**w <= threshold:
                certs.append((a,w))
            comparisons += 1
        assert total == counts[target] * q**r
        if counts[target] == 0:
            assert certs
            rejected += 1
        elif certs:
            short_but_feasible += 1
    if q in (3,5):
        quantum, _, _, _ = bound_controls(columns, r, q)
        if quantum < 1:
            assert rejected == short_but_feasible == 0
            assert all((q-1)**w > 2*(q-1)*q**r for _,w in weights)
    return q**r, comparisons, rejected, short_but_feasible


def checks():
    rng = Random(190745)
    totals = [0]*4
    per_field = {}
    for q in (3,5,9):
        bad = 0
        for r in ((1,2,3) if q == 3 else (1,2)):
            eye = [tuple(int(i == j) for i in range(r)) for j in range(r)]
            for i in range(24):
                extra = [tuple(rng.randrange(q) for _ in range(r)) for _ in range(i % 7)]
                cols = eye + extra
                if i % 5 == 0:
                    cols = cols * 7  # easy instances, including informative fine bounds
                result = check_matrix(q, cols, [rng.randrange(q) for _ in cols])
                totals = [a+b for a,b in zip(totals, result)]
                bad += result[2]
        per_field[q] = bad
    assert all(per_field.values()) and all(totals)
    # Exactly on the homogeneous endpoint: a single nonzero column has no zero-syndrome word.
    for q in (3,5,9):
        assert check_matrix(q, [(1,)], [0]) == (q, q, 1, 0)
    # The shortened fine bound is stronger than a low-weight test alone.
    from check_full_support_on_regular_column_directions import support
    dense = [(1,0)]*3 + [(0,1)]*3 + [(1,1)]*3
    assert min(2**len(support(dense, a, 3)) for a in dual_lines(2,3)) > 2*2*3**2
    assert bound_controls(dense, 2, 3)[0] > Fraction(1)
    return totals, per_field


if __name__ == "__main__":
    numbers, fields = checks()
    print("Full syndrome counts, signed projective terms, NO certificates, feasible controls:", *numbers)
    print("Infeasible cases by field order:", fields)
