"""Pretty-good measurement budget for having one free sign on every parity."""
from math import sqrt

import numpy as np

from the_price_of_hidden_word_parities import code


def root(a, power=.5):
    e, u = np.linalg.eigh(a)
    assert np.min(e) > -1.e-9
    # Support pseudoinverse. Keep the representation finite.
    keep = e > 1.e-12
    return (u[:, keep]*e[keep]**power)@u[:, keep].conj().T


def fidelity(a, b):
    """Root fidelity, i.e. the trace norm of the product."""
    return np.linalg.norm(root(a)@root(b), 'nuc')


def audit(k, ensemble):
    C = code(k)
    assert len(ensemble) == len(C)
    omega = np.mean(ensemble, axis=0)
    inv = root(omega, -.5)
    z = np.array([np.trace(e@inv@e@inv).real for e in ensemble])
    p = np.mean(z)/len(C)
    totals = []
    for c in C.T:
        a, b = (np.mean(ensemble[c == sign], axis=0) for sign in (1, -1))
        delta = (a-b)/2
        cost = np.trace(delta@inv@delta@inv).real
        free = np.linalg.norm(delta, 'nuc')
        # Any negative-support kernel is a unilateral access test.
        R = np.eye(len(omega))-root(b, 0.)
        h = np.trace(R@a).real
        assert free**2 <= cost+1.e-10
        assert h/2 <= cost+1.e-10
        f = fidelity(a, b)
        assert 1-cost <= f+1.e-10
        totals.append((cost, f, free, h))
    assert abs(1+sum(t[0] for t in totals)-len(C)*p) < 1.e-9
    return p, np.array(totals)


def grouping(k, bits):
    """Retain bits - 1 coordinates and one quadratic bit on the remaining pairs."""
    if not 1 <= bits <= k:
        raise ValueError
    if k == bits:
        return np.arange(1 << k)
    length = k-bits+1
    n = 1 << (bits-1)

    def label(x):
        suffix = x >> (bits-1)
        a = sum((suffix >> i) & (suffix >> (i+1)) & 1 for i in range(0, length-1, 2))
        return (x % n)+n*(a & 1)

    return np.array([label(x) for x in range(1 << k)])


def gap(C, labels, size):
    return np.sum(np.abs(np.eye(size)[labels].T@C))/C.size


def controlled_qubit(cosine, orientation):
    """Nonzero parity 1 pays on orientation +1 or -1; its sibling is an address."""
    C = code(2)
    active = C[:, 0] == orientation
    sine = sqrt(1-cosine**2)
    psi = np.column_stack((np.where(active, cosine, 1.), active*C[:, 1]*sine))
    X = np.array([[0., 1.], [1., 0.]])
    Z = np.diag([1., -1.])
    score = np.stack((orientation*(cosine*X-sine*Z), X, orientation*X))
    return psi, score
