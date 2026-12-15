"""Re-read printed ternary slots, then test active and recombined clocks."""
from math import cosh, log, sqrt

import numpy as np

from charging_active_queries_in_a_tilted_late_response import (
    constants, entropy_cost, integral, qubit_memory, rate, relative_checks,
)
from check_ordered_queries_on_the_tripartite_shift import adversary, checks


def main():
    G, labels, raw = physical()
    A = sqrt(392)/9
    x = np.array([v[0, 0, 0, 4] for v in raw])
    z = 1-np.array([v[0, 1, 0, 4] for v in raw])
    duration = 1+x
    signal = labels*(1-2*(x ^ z))
    response = x*signal
    assert duration.mean() == 1.5 and response.mean() == .25
    assert signal.mean() == .5
    # Without the live price, even the top vector violates the desired
    # zero-growth estimate at d=0. The unweighted charge suffices there.
    assert 0 < response.mean() <= 2*duration.mean()/A
    print("active", response.mean(), duration.mean())
    for s in (0., .2, 8.):
        floor, defect, norm = relative_checks(G, response, duration, s)
        print("relative", s, floor, defect, norm)
        if s == 0.:
            assert abs(floor-1) < 1.e-10 and defect < 4/A
        if s == .2:
            C, tau, price = constants(A, 2, s)
            assert .999 < floor < 1 and defect < price and norm <= C*cosh(s/2)
            for lam in (.02, .3, 1.5):
                b, t, info, mgf = qubit_memory(response, duration, price, lam)
                assert b > .25 and t > 0 and info > 0 and mgf <= 2*log(cosh(C*lam))/tau
                print("noncommuting", lam, b, t, info, mgf)
        if s == 8.:
            assert floor < -.6
            try:
                constants(A, 2, s)
            except ValueError:
                pass
            else:
                raise AssertionError("large tilt accepted")

    p = 1/256
    # Classical early stop, followed by the one-or-two-query strategy.
    print("measured", p*response.mean(), p*duration.mean())
    # Instead accumulate both phases on the active amplitude and interfere.
    a = np.full(len(G), sqrt(1-p))
    b = sqrt(p)*(1-2*(x ^ z))
    assert np.allclose(a*a+b*b, 1)
    coherent = np.mean(labels*((a+b)**2-(a-b)**2)/2)
    assert abs(coherent-sqrt(p*(1-p))) < 1.e-12
    assert coherent > 2*(2*p)/A
    print("recombined", coherent, 2*p, "physical slots", 2)

    for s in (.1, 1, 3, 8):
        C, tau, _ = constants(2**20, 1000, s)
        for lam in (.01, .1, 1., 4., 10.):
            integral(C, tau, lam)
    print("quadratures", 20)

    for bias in (.5, 1.e-8, 1.):
        ratios = []
        for j in (8, 16, 32, 64):
            p = 2.**(-3*j)
            A = 2**64
            cap = int(sqrt(p)*A)
            bound = rate(A, cap, j*log(2), bias, p*bias*A)
            ratios.append(bound/entropy_cost(bias))
        print("rate ratio", bias, ratios)
        assert ratios == sorted(ratios) and ratios[-1] > .9999999


def physical():
    positive, negative, raw = checks()
    G, y = adversary(positive, negative, raw)
    G = G/392
    assert np.max(abs(G+G*y[:, None]*y[None, :])) == 0
    assert np.allclose(G.sum(axis=0), 1.)
    return G, y, raw


if __name__ == "__main__":
    main()
