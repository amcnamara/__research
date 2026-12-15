"""Exact XOR checks with the reference kept, erased, or reweighted.

Run with SymPy 1.14.  A small nonzero positive direction must be preserved
even in a game already close to unit bias with a constant negative answer.
"""
from sympy import I, Matrix, Rational as Q, diag, eye, zeros, kronecker_product

import deciding_perfect_play_by_two_trace_tests as original
from testing_three_kinds_of_perfect_play_in_one_paired_algebra import (
    blocks, check, clean, first, mean)


def weak(sign_bit):
    e = eye(4)[:, 0]
    w = Matrix([0, 1, I, 1])
    q = Q(1, 2**sign_bit)
    m = (q*e*e.H-w*w.H)/(3+q)
    assert m.trace() == -1+2*q/(3+q)
    assert original.signature(m) == eye(4)-Q(2, 3)*w*w.H
    tables = original.xor_tables(m, 2)
    # Independently restore the reference slots in the spectral basis.
    a, b = e.reshape(2, 2), w.reshape(2, 2)
    projected = blocks([a, b])
    for i, j in projected:
        s = (q if i == j == 0 else 1)/(3+q) if i == j else 1
        c = clean(4*s*projected[i, j])
        assert tables[0][i, j] == c and tables[1][i, j] == (-1)**(i+j)*c
    missing = tuple({ij: x if ij[0] == ij[1] else zeros(2)
                     for ij, x in t.items()} for t in tables)
    assert missing[0] == missing[1] and first(missing)[:2] == (None, None)
    assert check(tables, (False,)*3)[:2] == (1, 1)
    # No normalization of the common square roots is required. Even an
    # asymmetric scaling is safe if used in both lists on that letter.
    weights = (1+I, 2, 1-3*I, -1)
    alt = tuple({k: x if k[0] == k[1] else clean(weights[2*k[0]+k[1]]*x)
                 for k, x in t.items()} for t in tables)
    assert first(alt) == first(tables)
    print("weak", sign_bit, "diagonal only yes, all no", first(tables))


def exchange(a, b, c):
    assert a*a+b*b == c*c and a*b
    v = eye(9)[:, 0]
    w = (a*eye(9)[:, 4]+b*I*eye(9)[:, 8])/c
    m = (v*w.H+w*v.H)/2
    assert original.signature(m) == eye(9)-(v-w)*(v-w).H
    known = [v.reshape(3, 3), w.reshape(3, 3)]
    direct = blocks(known), blocks(known[::-1])
    assert mean(direct[0]) == mean(direct[1])
    assert first(direct) == (2, 2, 2)
    result = check(original.xor_tables(m, 3), (False, False, True))
    assert result == first(direct)
    print("exchange", a, b, c, result)


def reflections():
    for k in (0, 2, 67):
        col = Matrix([1, 1+I*2**k])
        local = clean(eye(2) - 2*col*col.H/(col.H*col)[0])
        s = kronecker_product(local, eye(2))
        m = clean(s/4)
        assert clean(s*s) == eye(4) and clean(s*m).trace() == 1
        assert original.signature(m) == s
        check(original.xor_tables(m, 2), (True,)*3)
    print("complex product reflections", 3)


def factors():
    # Two conjugate roots of one sign in each sector, repeated twice.
    a = Matrix([[4, 1+I], [1-I, 2]])
    assert a.det() == 6 and a.trace()**2 - 4*a.det() == 12
    m = diag(a, a, -a, -a)/(4*a.trace())
    s = diag(eye(4), -eye(4))
    assert original.signature(m) == s
    print("repeated", check(original.xor_tables(m, 2), (True,)*3))
    for k in (7, 127, 521):
        # Mixed signs of the irreducible factor.  Norm is strictly below one.
        tiny = Q(1, 2**k)
        u = Matrix([[1, tiny], [tiny, -1]])/(2+tiny)
        assert 4*(1+tiny**2) < (2+tiny)**2
        assert original.signature(u) is None
        assert original.signature((1-tiny)*m) is None
    # Each sign can have its own one-dimensional support.
    assert original.signature(diag(1, 0, 0)) == eye(3)
    assert original.signature(diag(-1, 0, 0)) == diag(-1, 1, 1)
    print("lost norm rejected", 6)


if __name__ == '__main__':
    for exponent in (0, 7, 127, 521):
        weak(exponent)
    for triangle in ((3, 4, 5), (20, 21, 29)):
        exchange(*triangle)
    reflections()
    factors()
