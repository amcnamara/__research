"""First full steering sweep under the two neighboring bath weights.

The angular thresholds use rational enclosures. The clock and trace
comparisons are numerical controls of a local limit, not hit estimates.
"""

from fractions import Fraction as F
from math import comb, sqrt

import mpmath as mp
import numpy as np

from fresh_walk_work_and_classical_native_sat_passage import HOT, COLD, EPS, root


def bounds():
    def angle(lo, hi):
        # First 12 terms and a geometric bound for the positive remainder.
        def series(x):
            return sum(F(comb(2*j, j), 4**j*(2*j+1))*x**(2*j+1) for j in range(12))

        def down(q):
            return F((q*10**16)//1, 10**16)

        x, y = down(lo), down(hi)+F(1, 10**16)
        assert 0 < x < y < F(1, 8)
        return series(x), series(y)+y**25/(1-y*y)

    a, b = HOT, COLD
    c = root((1+a)*(1+b))
    t = root(a)-root(b)
    small, large = angle((t-EPS)/(c+EPS), (t+EPS)/c)
    assert F(10089421, 10**11) < small < large < F(10089422, 10**11)
    for w in (a, b):
        t = root(2*w*a)
        c = (1+w)*(1+a)
        lo, hi = angle(root((w+a-t-EPS)/c), root((w+a-t)/c)+EPS)
        assert lo-1133*large > F(1875, 10**8)
        assert 1134*small-hi > F(45, 10**6)
        print('certified angle ratio lies between', float(lo/large)-1e-10,
              'and', float(hi/small)+1e-10)


def steer(first, other):
    mp.mp.dps = 70

    def axis(w):
        return mp.atan(mp.sqrt(mp.mpf(w.numerator)/w.denominator))

    def g(x):
        return mp.matrix([mp.cos(x), mp.sin(x)])

    def e(x):
        return mp.matrix([mp.sin(x), -mp.cos(x)])

    def frame(x):
        return np.column_stack((
            np.array(list(g(x)), float), np.array(list(e(x)), float)))

    def pair(x):
        u, v = frame(x).T
        w = float(mp.tan(x)**2)
        basis = np.column_stack((np.kron(u, u),
                                 (np.kron(u, v)+np.kron(v, u))/sqrt(2),
                                 np.kron(v, v)))
        j = np.array([sqrt(2*w), w-1])/sqrt(1+w*w)
        M = np.diag([0, 59., 118.])
        M[1:, 1:] += np.outer(j, j)
        values, vec = np.linalg.eigh(M)
        return values, basis@vec

    x, y = axis(first), axis(other)
    gap = abs(x-y)
    z = g(axis(HOT))
    z[1] *= mp.exp(mp.j*mp.pi/4)
    v = np.array(list(z), complex)
    double = np.kron(v, v)
    steps, physical, isolated = [], 0, []
    weights = [pair(x), pair(y)]
    for j in range(1134):
        A, B = mp.fdot(g(x), z), mp.fdot(e(x), z)
        c, d = mp.cos(x-y), mp.sin(x-y)
        phase = mp.arg(A*d/B)
        if j == 1132:
            low, high = abs(A*c), abs(B*d)
            phase += mp.acos((c*c-low**2-high**2)/(2*low*high))
        phase %= 2*mp.pi
        z = A*g(x)+mp.exp(mp.j*phase)*B*e(x)
        assert abs(mp.norm(z)-1) < mp.mpf('1e-55')
        value = mp.asin(abs(mp.fdot(e(y), z)))
        if j == 1132:
            assert abs(value-gap) < mp.mpf('1e-52')
        if j < 1133:
            assert value > mp.mpf('.00001875')
        s = float(phase)/60
        steps.append(s)
        energies, cols = weights[j % 2]
        double = cols@(np.exp(1j*s*energies)*(cols.T@double))
        # Isolated-only population. Predict the selected sign's local clock
        # by its energy fraction before the pulse.
        u = float(abs(B)**2)
        physical += 2*s*sqrt(u-u*u/4)
        isolated.append(u)
        x, y = y, x
    assert value < mp.mpf('1e-50')
    g2 = np.kron(frame(x)[:, 0], frame(x)[:, 0])
    miss = np.linalg.norm(double-g2*(g2@double))
    assert .1606 < miss < .1607
    print('first axis, total time, isolated-only discrete time/N, pair residual',
          first, sum(steps), physical, miss)
    return steps[0], isolated[0]


def binomial(n, p):
    m = int((n+1)*p)
    v = np.ones(n+1)
    k = np.arange(1, n+1)
    r = ((n-k+1)/k)*(p/(1-p))
    v[:m] = np.cumprod(1/r[:m][::-1])[::-1]
    v[m+1:] = np.cumprod(r[m:])
    return v/v.sum()


def one_pulse(first, s, u):
    # M identical nonintersecting 60-site retained stars. Sum all arcs.
    a, w = float(HOT), float(first)
    start = np.sqrt([1, a])*[1, np.exp(1j*np.pi/4)]/sqrt(1+a)
    R = np.array([[1, sqrt(w)], [sqrt(w), -1]])/sqrt(1+w)
    c = R.T@start
    assert abs(abs(c[1])**2-u) < 1e-14
    goal = sum(abs(R[1]@(c*np.exp(1j*d*60*s*np.arange(2))))**2
               for d in (-1, 1))/2
    # In the energy basis condition on the number of other excitations.
    for m in (1, 32, 512, 8192, 131072):
        t = round(60*m*2*s*sqrt(u-u*u/4))
        mult = binomial(m-1, u)
        d = 1-(np.arange(m+1)/m)/2
        th = np.arccos(d[1:])
        q = np.r_[t, np.sin(t*th)/np.sin(th)]
        p = np.r_[1-t, np.sin((1-t)*th)/np.sin(th)]

        def vectors(v):
            return np.column_stack((v[:-1], v[1:]))*c

        left, right, discr = vectors(p), vectors(q), vectors(d*q)
        y, z, dz = [r@R[1] for r in (left, right, discr)]
        # R_swap^* A R_swap = A + (w/(1+w)-A)/(2m)
        norm = (abs(left)**2+abs(right)**2+2*(left.conj()*discr).real).sum(axis=1)
        assert abs(mult@norm-1) < 1e-8
        final = mult@(abs(y)**2 + 2*(y.conj()*dz).real + abs(z)**2 +
                      (w/(1+w)*(abs(right)**2).sum(axis=1)-abs(z)**2)/(2*m))
        print('single pulse', m, t, 'error probability vs two signs',
              round(final, 10), round(goal, 10))
    assert abs(final-goal) < 2e-5


if __name__ == '__main__':
    bounds()
    for first, other in ((HOT, COLD), (COLD, HOT)):
        one_pulse(first, *steer(first, other))
