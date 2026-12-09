"""Exact observed marginals, spectral labels and a classical full-word replacement."""

from fractions import Fraction
from itertools import product

from sympy import I, Matrix, Rational, diag, eye, kronecker_product as kron, simplify, sqrt, trace


def project(vector):
    return vector * vector.H


def mean(ket, effect):
    return simplify((ket.H * effect * ket)[0])


def outcome(effect, bit):
    return effect if bit else eye(effect.rows) - effect


def split_pair(t, phase):
    return Matrix([sqrt(t), 0, 0, phase * sqrt(1-t)])


def leaf_projector(phase):
    return project(Matrix([1, phase]) / sqrt(2))


def pure_labels():
    # The single-excitation coordinates of a rank-one effect determine all its effective spectra.
    a = 1 / sqrt(2)
    b = Rational(1, 2)
    central = project(Matrix([a, b, b, 0]))
    rho = diag(1, 0)
    one = central.extract([0, 2], [0, 2])
    assert central.extract([0, 1], [0, 1]) == one and rho * one != one * rho
    high = one.trace()
    label_probability = trace(rho * one / high)
    assert high == Rational(3, 4) and label_probability == Rational(2, 3)
    assert trace(kron(rho, rho) * central) == Rational(1, 2)
    assert Rational(1, 2) / label_probability**2 == Rational(9, 8)
    for d in range(1, 81):
        m = Fraction(1, 2)
        eigenvalue = m + (1-m)/d
        required = m / (m/eigenvalue)**d
        assert required == Fraction(1, 2) * Fraction(d+1, d)**d
        assert (required == 1) if d == 1 else (required > 1)
    print('Pure noncommuting one-site effects, fair all-high probability and required response',
          high, label_probability**2, Rational(9, 8), flush=True)


def observed_pair_obstruction():
    t = Rational(7, 8)
    rho = diag(t, 1-t)
    left_state, right_state = split_pair(t, 1), split_pair(t, I)
    state = kron(left_state, right_state)
    left, right = leaf_projector(1), leaf_projector(I)
    a, b = sqrt(Rational(25, 42)), sqrt(Rational(17, 84))
    effect = project(Matrix([a, b, b, 0]))
    single = t * effect.extract([0, 2], [0, 2]) + (1-t) * effect.extract([1, 3], [1, 3])
    assert single == t * effect.extract([0, 1], [0, 1]) + (1-t) * effect.extract([2, 3], [2, 3])
    assert rho * single != single * rho and trace(rho * single) == Rational(1, 2)
    gap = sqrt(single.trace()**2 - 4*single.det())
    low, high = (single.trace()-gap)/2, (single.trace()+gap)/2
    high_projector = (single-low*eye(2))/gap
    assert (high_projector**2 - high_projector).applyfunc(simplify) == Matrix.zeros(2)
    p = simplify(trace(rho * high_projector))
    assert Rational(2, 3) < p < Rational(7, 10) and 0 < low < Rational(1, 140)
    law = {}
    for x, y, hub in product((0, 1), repeat=3):
        direct = mean(state, kron(outcome(left, x), outcome(effect, hub), outcome(right, y)))
        steered = (a*t + (2*x + 2*y - 2)*b*sqrt(t*(1-t)))**2
        recreated = (steered if hub else 1-steered) / 4
        assert simplify(direct - recreated) == 0
        law[x, y, hub] = direct
    assert simplify(sum(law.values()) - 1) == 0
    assert all(simplify(sum(v for word, v in law.items() if word[i]) - Rational(1, 2)) == 0 for i in range(3))
    for side, source, leaf in [(0, left_state, left), (1, right_state, right)]:
        table = Matrix.zeros(2, 2)
        for x, j in product((0, 1), repeat=2):
            leaf_read = outcome(leaf, x)
            hub_read = outcome(high_projector, j)
            pair = kron(leaf_read, hub_read) if side == 0 else kron(hub_read, leaf_read)
            table[x, j] = mean(source, pair)
        assert simplify(table.det()) != 0 and simplify(table[0,1] + table[1,1] - p) == 0
        for x in (0, 1):
            observed = sum(v for word, v in law.items() if word[side] == x and word[2])
            assert simplify(table[x,0]*low + table[x,1]*high - observed) == 0
        assert simplify(table[1,1] - p/2) != 0
    q = 1-p
    # Same-sign leaf responses must concentrate the fair hub output on the high/high label pair.
    assert Rational(49, 100) + Rational(2, 3*140) < Rational(1, 2)
    assert simplify(Rational(1, 2) - p**2 - 2*q*low).is_positive
    # Opposite signs would make the independent low/low event too large.
    assert simplify(q**2 - 2*q*low).is_positive
    print('Eight exact full atoms, two invertible source channels, same/opposite sign feasibility slacks',
          float(Rational(1, 2) - p**2 - 2*q*low), float(q**2 - 2*q*low), flush=True)


def commuting_tree():
    x = Matrix([[0, 1], [1, 0]])
    z = diag(1, -1)
    hub = (eye(4) + (kron(z, eye(2)) + kron(eye(2), z) + kron(x, x))/4)/2
    state = kron(split_pair(Rational(1, 2), 1), split_pair(Rational(1, 2), 1))
    leaf = leaf_projector(1)
    law = {word: mean(state, kron(outcome(leaf, word[0]), outcome(hub, word[2]), outcome(leaf, word[1])))
           for word in product((0, 1), repeat=3)}
    one = (hub.extract([0, 2], [0, 2]) + hub.extract([1, 3], [1, 3])) / 2
    assert one == (eye(2)+z/4)/2
    assert all(mean(split_pair(Rational(1, 2), 1), kron(outcome(leaf, a), outcome(diag(1,0), b)))
               == Rational(1,4) for a,b in product((0,1),repeat=2))
    for i in (0, 1):
        for a, b in product((0, 1), repeat=2):
            assert sum(p for word, p in law.items() if word[i] == a and word[2] == b) == Rational(1,4)
    for (a,b,c), prob in law.items():
        conditional = (1 + Rational((2*a-1)*(2*b-1), 4))/2
        assert prob == (conditional if c else 1-conditional)/4
    distance = sum(abs(p-Rational(1, 8)) for p in law.values())/2
    assert distance == Rational(1, 8)
    print('Commuting tree, eight pair atoms, full law total variation from the spectral protocol', distance)


if __name__ == '__main__':
    pure_labels()
    observed_pair_obstruction()
    commuting_tree()
