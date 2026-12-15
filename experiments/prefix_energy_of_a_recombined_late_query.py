"""Coherently shorten a signed reader that keeps reusing the same flag.

Each step rotates a two-component real state, then applies a signed
query on component one. All addresses refer to the *same* input.
"""
from math import asin, cos, exp, log, sin, sqrt

import numpy as np

from charging_active_queries_in_a_tilted_late_response import constants, entropy_cost


def rotation(angle):
    c, s = cos(angle), sin(angle)
    return np.array([[c, -s], [s, c]])


def schedule(digits, h, beta, basis=0., reverse=False):
    """Powers of a rotation followed by four controlled physical phases."""
    if h < 2 or h % 2 or not 0 < beta <= 1 or digits.shape[1] != 4:
        raise ValueError((h, beta))
    ops = np.tile(np.eye(2), (4*h, 1, 1))
    ops[::4] = rotation(asin(beta)/h)
    ops[0] = ops[0]@rotation(basis)
    phases = np.tile(digits, (1, h))
    if reverse:
        phases[:, ::4] *= -1
    return phases, ops


def read(psi, phases, ops):
    """Reference output and the stack of pre-query active amplitudes."""
    p = psi
    hist = np.empty_like(phases, dtype=float)
    for i, gate in enumerate(ops):
        p = p@gate.T
        hist[:, i] = p[:, 1]
        p[:, 1] *= phases[:, i]
    return p, hist


def norms(x):
    return (x*x).sum(axis=-1)


def shorten(psi, phases, ops, K, initial=None):
    """Use K port positions and a single quantum input, with no cloning.

    The simulation retains only the component of the external output
    at the uniform port. The other components receive score zero.
    """
    if K < 1:
        raise ValueError(K)
    # One orthogonal component for each original invocation, all accessed
    # by one call on the corresponding superposition of addresses.
    c = np.zeros_like(phases, dtype=float) if initial is None else initial/sqrt(K)
    exposed = np.zeros_like(psi)
    energy = np.zeros(len(psi))
    for _ in range(K):
        p = psi/sqrt(K)
        energy += norms(c)
        c *= phases
        for i, gate in enumerate(ops):
            p = p@gate.T
            p[:, 1], c[:, i] = c[:, i].copy(), p[:, 1].copy()
        exposed += p/sqrt(K)
    return exposed, energy, c


def score(p, beta):
    return beta*(p[:, 1]**2-p[:, 0]**2)+2*sqrt(1-beta**2)*p[:, 0]*p[:, 1]


def rate(A, bias, mean, S, K):
    """Lower bound on mutual information per history in bits."""
    if not (0 <= bias <= 1 and mean >= 0 and K >= 1 and K == int(K)):
        raise ValueError((bias, mean, K))
    T = K-1
    C, tau, _ = constants(A, T, S)
    loss = 2*sqrt(mean/K)+8*sqrt(2*T*mean)*exp(S)/A
    return entropy_cost(tau/C*max(0, bias-loss))/tau


def calibrated(A, bias, p):
    S = -log(p)/2
    return rate(A, bias, p*A*bias*bias, S, int(A*exp(-S))+1)
