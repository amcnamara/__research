"""A whole 15+15 phase followed by local measurements on the free tree."""

from fractions import Fraction as F
from itertools import product
from math import cos, exp, log, pi, sin, sqrt

import numpy as np

from check_fair_full_incidence_neighborhoods_on_registered_sat_stars import (
    DEGREE, COST_TILT, COUNT_TILT, log_bounds, physical_histogram,
)
from check_growing_exterior_balls_on_registered_sat_stars import cost
from receiving_a_pair_phase_next_to_a_retained_sat_equation import branch

I = np.eye(2)
Z = np.diag([1., -1.])
Y = np.array([[0, -1j], [1j, 0]])


def margins():
    n = F(59522)
    q = n-F(2041, 1000)
    z, u = COST_TILT, COUNT_TILT
    h = physical_histogram(15)
    assert len(h) == 376
    m = sum(v*z**f*u**(k-30) for (f, k), v in h.items())/2**60
    lr = F(45, 16)*log_bounds(z)[0] - log_bounds(m)[1]
    assert lr > log_bounds(F(2))[1]/n
    assert -log_bounds(z)[0] < F(51, 10000)
    # Use e > 2.71 by the first six terms.
    assert 1+1+F(1, 2)+F(1, 6)+F(1, 24)+F(1, 120) > F(271, 100)
    lo = F(45, 16) + (lr - log_bounds(F(2))[1]/(F(271, 100)*q))/(-log_bounds(z)[0])
    hi = F(28135, 10000)*n/q
    assert hi < F(28136, 10000) < F(281375, 100000) < F(281394, 100000) < lo
    print("eligible lower, hit upper", float(lo), float(hi))


def bank(arm, effect):
    # In each bank group the two-copy matrix by its ket and bra counts
    # of 00 and 11. New pair indices are 00,01,10,11 before grouping.
    test = np.kron(effect, effect)
    coarse = np.eye(4)[:, (0, 1, 3)].copy()
    coarse[2, 1] = 1
    data = [coarse.T@a@coarse for a in (np.eye(4)-test, test)]
    idx = [(0, 0)]
    table = np.ones((1, 1, 1), complex)
    multiplicity = np.ones(1)
    for j in range(1, arm+1):
        new = [(a, b) for a in range(j+1) for b in range(j+1-a)]
        numbering = {x: i for i, x in enumerate(new)}
        dest = [np.array([numbering[a+c, b+d] for a, b in idx])
                for c, d in ((1, 0), (0, 0), (0, 1))]
        updated = np.zeros((j+1, len(new), len(new)), complex)
        counts = np.zeros(len(new))
        for i, d in enumerate(dest):
            counts[d] += (1+(i == 1))*multiplicity
            for k, e in enumerate(dest):
                for bit, mat in enumerate(data):
                    updated[bit:bit+j, d[:, None], e] += mat[i, k]*table
        table, idx, multiplicity = updated, new, counts
    table /= np.sqrt(np.outer(multiplicity, multiplicity))
    assert abs(table.sum(axis=0)-np.eye(len(idx))).max() < 1e-11
    return np.asarray(idx), np.sqrt(multiplicity/4**arm), table


def joint(arm, effect, angle, kind):
    idx, v, pieces = bank(arm, effect)
    a, b = idx.T
    if kind == 'native':
        score = np.minimum.outer(a, a) + np.minimum.outer(b, b)
    elif kind == 'parity':
        score = (a+b) % 2
        score = np.bitwise_xor.outer(score, score)
    else:
        raise ValueError(kind)
    wave = np.exp(1j*angle*score) * np.outer(v, v)
    # Marginalize to the actual minimum by summing the joint upper tails.
    value = 0.
    mat = np.zeros_like(wave)
    for k in range(arm, 0, -1):
        mat += pieces[k]
        value += np.vdot(wave, mat@wave@mat.T)
    assert abs(value.imag) < 1e-10
    return value.real


def literal(arm, a, b, theta, kind):
    # Independent small signed-state density calculation, no count grouping.
    rows = np.array(list(product((0, 1), repeat=4*arm)))
    def cost_on(word):
        count = (word[:, 0::2]*word[:, 1::2])
        return np.minimum(count[:, :arm].sum(axis=1), count[:, arm:].sum(axis=1))
    price = cost_on(rows)
    phase = price+cost_on(1-rows) if kind == 'native' else rows.sum(axis=1) % 2
    vector = np.exp(1j*theta*phase) / sqrt(len(rows))
    density = np.outer(vector, vector.conj()).reshape((2,)*(8*arm))
    observable = a*Z+b*Y
    tests = np.asarray([(I-observable)/2, (I+observable)/2])
    for j in range(4*arm):
        density = np.tensordot(density, tests, axes=((0, 4*arm-j), (2, 1)))
    law = density.ravel()
    assert abs(law.sum()-1) < 1e-12 and abs(law.imag).max() < 1e-12
    assert law.real.min() >= -1e-12
    return (price@law).real


def deficit(b):
    return ((1+b)*log(1+b)+(1-b)*log(1-b))/2


def probe(wave, tests):
    n = len(tests)
    density = np.outer(wave, wave.conj()).reshape((2,)*(2*n))
    for j, m in enumerate(tests):
        effects = np.asarray([(I-m)/2, (I+m)/2])
        density = np.tensordot(density, effects, axes=((0, n-j), (2, 1)))
    assert abs(density.sum()-1) < 1e-12 and abs(density.imag).max() < 1e-12
    assert density.real.min() > 0
    return density.real


def coherences(wave, n):
    # wave is normalized. Entry j is the X expectation for a real coherence.
    pairs = [np.moveaxis(wave.reshape((2,)*n), j, 0).reshape(2, -1) for j in range(n)]
    return np.array([2*np.vdot(y, x) for x, y in pairs])


def changes():
    rng = np.random.default_rng(50)
    n = 6
    trials = 0
    for even, rep in product((True, False), range(24)):
        theta = rng.uniform(-2, 2, 2**n)
        if even:
            theta = (theta+theta[::-1])/2
        wave = np.exp(1j*theta)/sqrt(2**n)
        if not even:
            phases = np.angle(coherences(wave, n))
            wave *= np.exp(1j*np.array(list(product((0, 1), repeat=n)))@phases)
        c = coherences(wave, n)
        assert abs(c.imag).max() < 1e-12
        tests = [Z]*n
        previous = 0.
        for j in rng.permutation(n):
            s = rng.uniform(-1, 1)
            phi = rng.uniform(-pi, pi)
            tests[j] = cos(phi)*Z+s*sin(phi)*Y
            law = probe(wave, tests)
            assert abs(law.take(0, axis=j).sum()-.5) < 1e-12
            kl = np.sum(law*np.log(2**n*law))
            assert kl-previous <= log(2)*s*s*(1-c[j].real**2)+1e-12
            previous = kl
            trials += 1
    print("arbitrary phase replacement steps", trials)
    # A freely chosen site phase can give a deterministic Y outcome
    # despite unit coherence modulus.
    v = np.array([1., 1j])/sqrt(2)
    assert abs(np.vdot(v, Y@v)-1) < 1e-12
    assert abs(abs(coherences(v, 1)[0])-1) < 1e-12


def check():
    changes()
    margins()
    tests = 0
    for arm, theta, a, b, kind in product(
            (1, 2), (0., .34, -.91), (.2, -.45), (0., .7), ('parity', 'native')):
        direct = literal(arm, a, b, theta, kind)
        grouped = joint(arm, (I+a*Z+b*Y)/2, theta, kind)
        assert abs(direct-grouped) < 1e-11
        tests += 1
    print("literal full densities", tests)
    mu = float(cost(15, 15))
    eta = 4*(cost(15, 15)-cost(14, 15))
    assert eta == F(16450166124840233, 2**55)
    assert abs(joint(15, (I+Z)/2, .931, 'native')-mu) < 1e-11
    print("stop at phased hot, dephased", round(mu, 11))
    # Free transverse rotations, then a genuine active retained neighbor
    # at each endpoint. The latter uses all 60 single-site conditional terms.
    r = branch(0, 0, 2.843)[2]
    for kind, rate in (('native', float(eta)), ('parity', 1.)):
        for angle in dict.fromkeys((1/sqrt(DEGREE), 1/sqrt(rate*DEGREE))):
            lam = 1-rate*(1-cos(angle))
            atten = lam**(DEGREE-1)
            charge = DEGREE*atten**2*(1-lam**2)*log(2)
            observed = DEGREE*rate*deficit(atten*sin(angle))
            assert 0 <= observed <= charge < .256
            print(kind, "first Y test times degree", round(observed, 8), round(charge, 8))
        for active, resp in enumerate(((1+1j)/sqrt(2), r)):
            # A retained neighbor occupies one of the D-1 other contacts.
            # All angles away from these central contact stars are zero.
            atten = lam**(DEGREE-1-active)
            a, b = resp.real, -resp.imag
            for sign in (-1, 1):
                # Pauli Z and Y responses in the local output basis.
                eff = (I+a*Z+b*atten*Y)/2
                value = joint(15, eff, sign*angle, kind)
                assert value > 2.81394
                print(kind, "a b, sign, native mean", round(a, 8), round(b, 8),
                      sign, round(value, 10))
    # The cost of failing to remove the largest charge can be exactly one.
    for probs in ((1., 0., 0.), (1., .99), (.15, .15, .15), (.01,)*100):
        largest, *tail = sorted(probs, reverse=True)
        zero, one = 1., 0.
        for p in tail:
            zero, one = (1-p)*zero, p*zero+(1-p)*one
        assert (1-largest)*one <= exp(-1)
    print("single incident effect with unit charge, all other effects zero", 1, 0)


if __name__ == '__main__':
    check()
