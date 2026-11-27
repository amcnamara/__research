"""Exact ordered measurement comparisons in a four-generator Clifford algebra."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod

DIM = 4
UNIT = {0: (1, 0)}
ROOTS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def scaled(operator, factor):
    return {p: (a*factor, b*factor) for p, (a, b) in operator.items()}


def add(left, right):
    result = left.copy()
    for p, (a, b) in right.items():
        c, d = result.get(p, (0, 0))
        result[p] = (a+c, b+d)
    return {p: z for p, z in result.items() if z != (0, 0)}


def multiply(left, right):
    # Raw words use generators in increasing order. Count cross inversions.
    result = {}
    for p, (a, b) in left.items():
        for r, (c, d) in right.items():
            swaps = sum((r % (1 << k)).bit_count()
                        for k in range(DIM) if p & (1 << k))
            sign = (-1)**swaps
            label = p ^ r
            x, y = result.get(label, (0, 0))
            result[label] = x+sign*(a*c-b*d), y+sign*(a*d+b*c)
    return {p: z for p, z in result.items() if z != (0, 0)}


def reflection(frame):
    # Frame directions have common denominator 5.
    h = len(frame)
    operator = {0: ROOTS[(h*(h-1)//2) % 4]}
    for vector in frame:
        operator = multiply(operator, {1 << k: (v, 0)
                                       for k, v in enumerate(vector) if v})
    denominator = 5**h
    assert multiply(operator, operator) == scaled(UNIT, denominator**2)
    return operator, denominator


def probabilities(sequence):
    operators = [reflection(frame) for frame in sequence]
    states = {(): UNIT}
    for operator, denominator in operators:
        states = {word+(s,): multiply(add(scaled(UNIT, denominator),
                                           scaled(operator, s)), state)
                  for word, state in states.items() for s in (-1, 1)}
    denominator = prod((2*d)**2 for _, d in operators)
    law = {word: F(sum(a*a+b*b for a, b in state.values()), denominator)
           for word, state in states.items()}
    assert sum(law.values()) == 1
    return law


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**i * a * determinant(
        [row[:i]+row[i+1:] for row in matrix[1:]])
               for i, a in enumerate(matrix[0]))


def minor(matrix, rows, cols):
    return determinant([[matrix[r][c] for c in cols] for r in rows])


def wedge_coords(frame, indices):
    return [F(minor(frame, range(len(frame)), cols), 5**len(frame))
            for cols in indices]


def exterior_pair(sequence, i, j):
    h = len(sequence[j])
    if len(sequence[i]) != h:
        return 0
    indices = tuple(combinations(range(DIM), h))
    current = wedge_coords(sequence[j], indices)
    for frame in reversed(sequence[i+1:j]):
        rotation = [[(-1)**len(frame) * (int(a == b) -
                     F(2*sum(v[a]*v[b] for v in frame), 25))
                     for b in range(DIM)] for a in range(DIM)]
        transformed = [sum(minor(rotation, rows, cols)*value
                           for cols, value in zip(indices, current))
                       for rows in indices]
        current = [(v+u)*F(1, 2) for v, u in zip(current, transformed)]
    return sum(v*u for v, u in zip(wedge_coords(sequence[i], indices), current))


def basis(labels):
    pivots = {}
    for label in labels:
        while label:
            p = label.bit_length()-1
            if p not in pivots:
                pivots[p] = label
                break
            label ^= pivots[p]
    return pivots


def in_span(label, pivots):
    while label:
        p = label.bit_length()-1
        if p not in pivots:
            return False
        label ^= pivots[p]
    return True


def cylinder(operators, evidence):
    displacement = []
    unchanged = []
    for (a, _), pin in zip(operators, evidence):
        anchor = next(iter(a))
        differences = [p ^ anchor for p in a]
        unchanged.append(differences)
        displacement.append(differences + ([anchor] if pin else []))
    cuts = []
    width = 0
    for t in range(len(operators)+1):
        cuts.append(basis(x for group in displacement[t:] for x in group))
        prefix = basis(x for group in unchanged[:t] for x in group)
        suffix = basis(x for group in unchanged[t:] for x in group)
        both = basis(list(prefix.values())+list(suffix.values()))
        width = max(width, len(prefix)+len(suffix)-len(both))
    numerator = UNIT
    denominator = 1
    for k, ((a, d), pin) in enumerate(zip(operators, evidence)):
        if pin:
            projector = add(scaled(UNIT, d), scaled(a, pin))
            numerator = multiply(multiply(projector, numerator), projector)
            denominator *= 4*d*d
        else:
            numerator = add(scaled(numerator, d*d), multiply(multiply(a, numerator), a))
            denominator *= 2*d*d
        numerator = {p: v for p, v in numerator.items() if in_span(p, cuts[k+1])}
        assert len(numerator) <= 2**(width+sum(1 for s in evidence if s))
    real, imag = numerator.get(0, (0, 0))
    assert imag == 0
    return F(real, denominator)


def run():
    a = (3, 4, 0, 0)
    b = (0, 0, 4, 3)
    c = (3, 0, 4, 0)
    d = (0, 4, 0, -3)
    e = (0, 0, 5, 0)
    f = (0, 0, 0, 5)
    planes = ((a, b), (c, d), (e, f))
    sites = (*planes, (a,), (c,), (a, e, f))
    pair_count = 0
    nonzero_interior = 0
    for order in ((0, 1, 3, 5, 4, 2), (4, 1, 3, 0, 2, 5),
                  (3, 2, 0, 5, 1, 4), (0, 3, 5, 1, 4, 2)):
        seq = tuple(sites[k] for k in order)
        law = probabilities(seq)
        for i, j in combinations(range(len(seq)), 2):
            native = sum(p*w[i]*w[j] for w, p in law.items())
            assert native == exterior_pair(seq, i, j)
            nonzero_interior += i+1 < j and native not in (0, 1, -1)
            pair_count += 1
    assert nonzero_interior > 0

    spin_count = 0
    for rest in permutations((b, c, d)):
        vectors = (a, *rest, e)
        law = probabilities([(v,) for v in vectors])
        dots = [F(sum(x*y for x, y in zip(v, w)), 25)
                for v, w in zip(vectors, vectors[1:])]
        for word, p in law.items():
            expected = F(1, 2)*prod((1+s*t*c)*F(1, 2)
                                    for s, t, c in zip(word, word[1:], dots))
            assert p == expected
            spin_count += 1

    seq = (planes[0], (c,), planes[1], (a, e, f), planes[2])
    law = probabilities(seq)
    operators = [reflection(frame) for frame in seq]
    cylinder_count = 0
    for evidence in product((-1, 0, 1), repeat=len(seq)):
        expected = sum(p for word, p in law.items() if all(
            not pin or pin == outcome for pin, outcome in zip(evidence, word)))
        assert cylinder(operators, evidence) == expected
        cylinder_count += 1
    print(f'{pair_count} exterior-power pairs, {spin_count} spin-factor words, '
          f'{cylinder_count} Pauli cylinders passed')


if __name__ == '__main__':
    run()
