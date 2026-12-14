"""Price a signed pair with a retained 60-site branch at either end."""

from fractions import Fraction as F
from itertools import product
from math import asin, cos, pi, sin, sqrt

import numpy as np

from check_growing_exterior_balls_on_registered_sat_stars import (
    DEGREE, bank_constants, check_curvature, cost,
)

HOT = F(3124503, 134217728)
COLD = F(780069, 33554432)
Z = np.array([1., 1., -1., -1.])


def branch(target, sign, clock, weight=60):
    # Normalized uniform states indexed by root bit and parity of the other 59.
    err = np.array([target, 1-target, 1-target, target])
    h = np.sqrt(float(HOT)**err / (2*(1 + float(HOT))))
    c = np.sqrt(float(COLD)**err / (1 + float(COLD)))
    blocks = np.outer(c, c)
    root = blocks * np.kron(np.ones((2, 2)), np.eye(2))
    leaf = blocks * np.kron(np.eye(2), np.ones((2, 2)))
    for b in (root, leaf):
        assert np.max(abs(b@b-b)) < 1e-13
    e, v = np.linalg.eigh(weight*np.eye(4)-root-(weight-1)*leaf)
    unitary = (v * np.exp(1j*clock*e)) @ v.T
    initial = h*Z**sign
    response = initial @ np.diag(Z) @ unitary.conj().T @ np.diag(Z) @ unitary @ initial
    assert abs(response) <= 1+1e-13
    return initial, unitary, response


def full(clock, labels, central, left, right, weight=60):
    x, g, y, h = labels
    l, u, r = branch(x, g, clock, weight)
    t, v, s = branch(y, h, clock, weight)
    # Two actual unmeasured fair neighbors. Read only the two central bits.
    z = np.array([1., -1.])
    theta = (central*Z[:, None, None, None]*Z[None, :, None, None]
             + left*Z[:, None, None, None]*z[None, None, :, None]
             + right*Z[None, :, None, None]*z[None, None, None, :])
    psi = np.outer(l, t)[:, :, None, None] * np.exp(-0.5j*theta) / 2
    out = np.kron(u, v) @ psi.reshape(16, 4)
    probs = (abs(out)**2).reshape(2, 2, 2, 2, 4).sum(axis=(1, 3, 4))
    assert np.max(abs(probs.sum(axis=0)-0.5)) < 1e-13
    assert np.max(abs(probs.sum(axis=1)-0.5)) < 1e-13
    actual = (probs[0, 0] + probs[1, 1] - probs[1, 0] - probs[0, 1])
    expected = -sin(central)*(cos(left)*r.imag*s.real + cos(right)*r.real*s.imag)
    assert actual**2 <= sin(central)**2*(cos(left)**2+cos(right)**2)+1e-13
    return actual, abs(actual-expected)


def check():
    gamma = bank_constants()
    check_curvature(gamma)
    mu = cost(15, 15)
    q = 59522 - F(1041, 1000)
    upper = F(75, 100000)
    assert gamma < F(457, 1000) and mu > F(28171, 10000)
    assert upper**2*30*q > 1
    bound = mu - 30*gamma/4*upper - 29/(32*q)
    hit = F(28135, 10000)*59522/q
    assert hit < F(281355, 100000) < F(2814, 1000) < F(28145, 10000) < bound
    print("mu, gamma, lower, hit", *(float(v) for v in (mu, gamma, bound, hit)))

    tests = [full(s, labels, a, l, r)
             for s, labels, a, l, r in product(
                 (0., 0.018, -0.07, 1.519, 2.843), product((0, 1), repeat=4),
                 (0., .77, -pi/2, pi), (0., .83, pi/2, pi), (0., -.52, pi/2))]
    assert max(d for _, d in tests) < 1e-13
    print("branch controls", len(tests), "largest absolute correlation",
          round(max(abs(c) for c, _ in tests), 10))
    samples = [full(2.843, (0, 0, 1, 0), .77, x, y)[0]
               for x, y in ((0., 0.), (.83, -.52), (pi/2, pi/2))]
    assert abs(samples[0]) > 1e-3 and abs(samples[-1]) < 1e-13
    print("active, attenuated, erased", *(round(c, 10)+0.0 for c in samples))
    # Unconstrained transverse response. This compares the independent
    # source bound and checks the repeated-pair exception on a cycle.
    theta = asin(1/sqrt(DEGREE))
    rho = sin(theta)*cos(theta)**(DEGREE-1)
    assert DEGREE*rho > 1000
    angle = pi/(4*64)
    effective = sin(64*angle)*cos(64*angle)
    independent = sin(angle)*cos(angle)**127
    assert abs(effective-.5) < 1e-13 and independent < .013
    assert 116*64*effective**2 > 237
    print("regular response times degree, repeated pair, mistaken split",
          *(round(c, 10) for c in (rho*DEGREE, effective, independent)))


if __name__ == "__main__":
    check()
