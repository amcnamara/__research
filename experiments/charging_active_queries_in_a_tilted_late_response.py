"""Finite diagnostics for measured query costs and the entropy envelope."""
from math import atanh, cosh, exp, expm1, log, log1p, sinh, tanh

import numpy as np


def entropy_cost(b):
    """Bits per balanced answer at correlation b (stable near zero)."""
    if not 0 <= b <= 1:
        raise ValueError(b)
    if b == 1:
        return 1.
    return (log1p(-b*b)/2+b*atanh(b))/log(2)


def constants(scale, cap, s):
    if not (scale >= 1 and cap >= 0 and cap == int(cap) and s > 0):
        raise ValueError((scale, cap, s))
    x = expm1(s/2)*cap/scale
    if x > .1:
        raise ValueError("outside the relative live-prefix estimate")
    c = x*exp(x)
    assert c < .125 and 1-2*c-c*c > .5 and 4*exp(2*x)*(1+c)**2 < 8
    return 2*exp(2*x)-1, tanh(s/2), 8*exp(s)/scale


def rate(scale, cap, s, bias, mean):
    if not (0 <= bias <= 1 and mean >= 0):
        raise ValueError((bias, mean))
    C, tau, price = constants(scale, cap, s)
    return entropy_cost(tau/C*max(0, bias-mean/(cap+1)-price*mean))/tau


def integral(C, tau, lam):
    """Check the path from the initial similarity to the actual moment."""
    L = C*lam
    nodes, weights = np.polynomial.legendre.leggauss(80)
    terms = []
    for node in nodes:
        h = L*(1+node)/2
        z = tau*sinh(h)/sinh(L)
        a = 2*C*tau*cosh(h)/(sinh(L)*(1-z*z))
        K = C*cosh(atanh(z))
        opt = 2*K*K/((a*a+4*K*K)**.5+a)
        d = (1-a/(a*a+4*K*K)**.5)/2
        assert abs(2*K*(d*(1-d))**.5-a*d-opt) < 2.e-9
        upper = C*sinh(L)/(tau*(cosh(L)+cosh(h)))
        assert opt <= upper+1.e-13
        terms.append((opt, upper))
    exact = log(cosh(L))/tau
    opt, envelope = weights@np.array(terms)*lam/2
    assert abs(exact-envelope) < 1.e-9 and opt <= exact+1.e-9
    return opt, envelope


def relative_checks(G, response, duration, s):
    """Return three extremal ratios on the active sector of the measured test."""
    eig, U = np.linalg.eigh((np.eye(len(G))-G)/2)
    weights = np.cosh(s*(eig[:, None]-eig[None, :])/2)

    def sym(M):
        return U@(weights*(U.T@M@U))@U.T

    inv = np.diag(1/np.sqrt(duration))
    B = np.diag(response)
    R = sym(B)
    return (np.linalg.eigvalsh(inv@sym(np.diag(duration))@inv)[0],
            np.linalg.norm(inv@(G@R+R@G)@inv, 2),
            np.linalg.norm(R, 2))


def qubit_memory(response, duration, price, lam):
    """Two incompatible flag measurements on one retained qubit per file."""
    flags = np.array([[[1., 0.], [0., 0.]], [[.5, .5], [.5, .5]]])
    assert np.linalg.norm(flags[1]@flags[0]-flags[0]@flags[1]) > .6

    def combine(v):
        return (v[:, None, None, None]*flags[0]+v[None, :, None, None]*flags[1])

    B, N = combine(response), combine(duration)
    # Advise using a largest eigenvector of B. Each reader measures its own
    # flag and charges its actual continuation, without sharing a second copy.
    _, V = np.linalg.eigh(B)
    rho = V[..., 1:2]@V.swapaxes(-1, -2)[..., 1:2, :]
    avg = rho.mean((0, 1))
    ev = np.linalg.eigvalsh(avg)
    info = -ev @ np.log2(ev)
    mean = lambda x: np.trace(x, axis1=-2, axis2=-1).mean()
    bias, cost = mean(B@rho)/2, mean(N@rho)/2
    vals, vecs = np.linalg.eigh(B-price*N)
    tilted = (vecs*np.exp(lam*vals)[..., None, :])@vecs.swapaxes(-1, -2)
    moment = log(mean(tilted@avg))
    assert lam*2*(bias-price*cost)-moment <= info*log(2)+1.e-11
    return bias, cost, info, moment
