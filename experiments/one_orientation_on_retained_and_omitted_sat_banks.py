"""Uncentered native quantum phase at every signed pivot.

Exact margin and conditional parity check. The entropy trials are
numerical comparisons of all branches of a small product measurement.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, cos, exp, factorial, log, pi, sin, sqrt

import numpy as np

from check_fair_full_incidence_neighborhoods_on_registered_sat_stars import (
    DEGREE, COST_TILT, COUNT_TILT, log_bounds, physical_histogram,
)
from one_full_phase_for_both_native_sat_banks import I, Z, Y, probe, coherences
from which_record_survives_a_second_signed_sat_walk import HOT, COLD


def bounds():
    ub = F(1748, 10**8)
    P = 59522
    r = (F(26, 25)+F(1, 10**6))/P
    assert r/(1-r) < ub
    hist = physical_histogram(15)
    z, u = COST_TILT, COUNT_TILT
    M = sum(n*z**f*u**(j-30) for (f, j), n in hist.items())/2**60
    rate = F(45, 16)*log_bounds(z)[0]-log_bounds(M)[1]
    ell = log_bounds(F(2))[1]
    entropy = 60*ell/(sum(F(1, factorial(k)) for k in range(10))*(DEGREE-129))
    assert entropy < F(42843, 10**10)
    assert entropy/2 < F(1464, 10**6)**2
    # Joint vulnerable-pair probability, before applying any single correction.
    # A pair differs from the fully corrected pair with probability at most 2*ub.
    contact = F(1, 4)+F(1464, 10**6)+2*ub
    assert contact < F(252, 1000)
    assert rate > entropy
    price = F(45, 16)+(rate-entropy)/(-log_bounds(z)[0])
    uncentered = price-60*ub*contact
    hit = F(28135, 10000)*P/(P-F(1041, 1000))
    assert hit < F(281355, 100000) < F(281362, 100000) < F(281369, 100000) < uncentered
    print('rate, entropy, fair, uncorrected, hit')
    print(*(f'{float(x):.12g}' for x in (rate, entropy, price, uncentered, hit)))


def signed(arm):
    # Δ=1 iff the mate is false, and the other bank is strictly ahead.
    changes = signed_sum = 0
    for i in range(arm):
        for j in range(i+1, arm+1):
            c = comb(arm-1, i)*comb(arm, j)
            remaining = 2*arm-1-i-j
            changes += c*3**remaining
            signed_sum -= c*(-1)**remaining
    return changes, signed_sum


def compare(arm):
    changes = signed_sum = 0
    for word in product((0, 1), repeat=4*arm-1):
        def loss(front):
            bits = (front,)+word
            k = [x*y for x, y in zip(bits[::2], bits[1::2])]
            return min(sum(k[:arm]), sum(k[arm:]))
        diff = loss(1)-loss(0)
        changes += diff
        signed_sum += (-1)**sum(word)*diff
    assert (changes, signed_sum) == signed(arm)


def bias():
    for arm in (1, 2, 3, 4):
        compare(arm)
    k, g = signed(15)
    h = F(k, 2**59)
    assert h == F(16450166124840233, 2**56) and g == -40116600
    print('changes / 2^59, signed changes', h, g)
    for t in (pi/4, .001):
        lam = 1+float(h)*(np.exp(-1j*t)-1)
        # Stable modulus and 1-cosine for a very shallow phase.
        fall = 2*sin(t/2)**2
        x = 1-2*float(h*(1-h))*fall
        assert abs(abs(lam)**2-x) < 1e-15
        print('angle, raw coherence, centered', t, lam, sqrt(x))
        if t == .001:
            parity = exp((DEGREE-2)/2*log(x))*(1-2*float(h))*(-fall)*g/2**59
            beta = 30*(1-COLD)/(1+COLD)
            change = -4*sqrt(COLD)/(1+COLD)*beta*2*sqrt(HOT)/(1+HOT)*parity
            print('second derivative at one retained contact and noise average',
                  change, change*1023/1025)
            assert -7.027e-17 < change < -7.026e-17


def random_measurements():
    rng = np.random.default_rng(525155)
    n = 6
    X = np.array([[0, 1], [1, 0]])
    count = 0
    for j in range(120):
        vec = np.exp(1j*rng.normal(size=2**n)*10**rng.uniform(-4, .5))/sqrt(2**n)
        lambdas = coherences(vec, n)
        measurements = [Z]*n
        old = 0.
        for i in rng.permutation(n):
            s = rng.uniform()
            a, b, c = rng.normal(size=3)
            l = sqrt(a*a+b*b+c*c)
            a, b, c = a/l, b/l, c/l
            # Supply a nonzero intercept, attenuate, then fair each marginal.
            intercept = rng.uniform(-.5, .5)
            raw = intercept*I+(1-abs(intercept))*(a*Z+s*(b*X+c*Y))
            z = lambdas[i]
            density = np.array([[1, z], [z.conjugate(), 1]])/2
            gamma = np.trace(raw@density).real
            measurements[i] = (raw-gamma*I)/(1+abs(gamma))
            law = probe(vec, measurements)
            assert abs(law.take(0, axis=i).sum()-.5) < 1e-12
            new = np.sum(law*np.log((2**n)*law))
            assert new-old <= s*s*log(2)*(1-abs(z)**2)+1e-11
            old = new
            count += 1
    print('nonzero intercept replacements', count)


if __name__ == '__main__':
    bounds()
    bias()
    random_measurements()
