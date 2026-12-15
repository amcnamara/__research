"""Direct active weights and compressed circuits on original digital positions."""
from math import asin, pi, sin, sqrt

import numpy as np

from check_late_queries_with_an_abrupt_measured_stop import physical
from prefix_energy_of_a_recombined_late_query import (
    calibrated, entropy_cost, norms, read, schedule, score, shorten,
)


def geometric(digits, labels, A):
    psi = np.tile([1., 0.], (len(digits), 1))
    for target in (1., .5, .001):
        for h in (2, 8, 128, 1024):
            costs = []
            for rev in (False, True):
                phases, gates = schedule(digits, h, target, reverse=rev)
                p, c = read(psi, phases, gates)
                assert np.allclose(norms(p), 1)
                signed = score(p, target)*labels*(-1)**rev
                assert np.max(abs(signed-target)) < 5.e-12
                u, v = [norms(c)[labels == y].mean() for y in (-1, 1)]
                assert sqrt(u*v) >= A*target**2/4
                costs.append((u, v))
            assert np.allclose(costs[0], costs[1][::-1])
            # When one side cancels, the other accumulates a rotation.
            t = asin(target)/h
            cheap = 2*h*sin(t)**2
            dear = 4*sum(sin(t*i)**2 for i in range(1, h+1))
            assert np.allclose(costs[0], [cheap, dear], rtol=1.e-10, atol=1.e-18)
            if h == 1024:
                print("recombined", target, 4*h, costs)
    # Omitting every phase call at the first port is harmless. Treating
    # the supplied nonzero initial catalyst as free would instead be exact.
    phases, gates = schedule(digits, 4, 1.)
    p, c = read(psi, phases, gates)
    with_c = shorten(psi, phases, gates, 1, c)[0]
    blank = shorten(psi, phases, gates, 1)[0]
    assert np.allclose(with_c, p)
    assert np.allclose(blank, blank[:1]) and not np.allclose(blank, p)
    assert abs(np.mean(labels*score(blank, 1.))) < 1.e-14


def one_memory(digits, labels):
    # Independent history data. A qubit is prepared from both inputs.
    n = len(labels)
    signs = np.array([labels.repeat(n), np.tile(labels, n)])
    a = .08*(signs[0]+signs[1])+.02*signs[0]*signs[1]-pi/32
    psi = np.column_stack((np.cos(a), np.sin(a)))
    rho = psi.T@psi/len(psi)
    e = np.linalg.eigvalsh(rho)
    print("information", -e@np.log2(e))
    beta = .6
    for i, basis in enumerate((0., pi/16)):
        phases, ops = schedule(digits, 4, beta, basis)
        phases = phases.repeat(n, 0) if i == 0 else np.tile(phases, (n, 1))
        expected, hist = read(psi, phases, ops)
        weight = norms(hist)
        assert min(weight) > 0
        bias = np.mean(signs[i]*score(expected, beta))
        assert bias > .5
        print("choice", i, bias, weight.mean())
        for K in (1, 2, 3, 8, 32, 128):
            exact, w0, c = shorten(psi, phases, ops, K, hist)
            assert np.allclose(c, hist/sqrt(K))
            assert np.allclose(exact, expected) and np.allclose(w0, weight)
            out, w, _ = shorten(psi, phases, ops, K)
            err = abs(score(out, beta)-score(expected, beta))
            assert np.max(norms(out-expected)-weight/K) < 1.e-12
            assert np.max(err-2*np.sqrt(weight/K)) < 1.e-12
            assert np.max(w-4*weight) < 1.e-12
            if K == 1:
                assert np.all(w == 0)
            if K == 128:
                # Starting at zero need not preserve the warm weight.
                assert max(w/weight) > 1.02
            if K in (3, 128):
                print("ports", K, "max ratio", max(w/weight), "score error", max(err))


def main():
    G, y, raw = physical()
    # At each first-arm public input x0=16u and y0=48-16v.
    # Bits 4 and 5 of y0 are complements of the corresponding bits of v.
    d = np.array([[(-1)**z[0, j, 0, a] for j in (0, 1) for a in (4, 5)]
                  for z in raw], dtype=int)
    assert np.array_equal(d.prod(axis=1), y)
    A = sqrt(392)/9
    for z in d.T:
        assert np.linalg.norm(G*(z[:, None] != z[None, :]), 2) <= 1/A+1.e-12
    geometric(d, y, A)
    one_memory(d, y)
    for A in (1, sqrt(392)/9, 2**40):
        for beta in (1, .5, 1.e-9):
            ratios = [calibrated(A, beta, 2.**(-4*j))/entropy_cost(beta)
                      for j in (6, 12, 24, 48)]
            print("rate", A, beta, ratios)
            assert ratios == sorted(ratios) and ratios[-1] > .999999


if __name__ == "__main__":
    main()
