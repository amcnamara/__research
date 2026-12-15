"""Absorb every enabled address in a coherent parity reader."""
from math import cos, sin, sqrt

import numpy as np


def walk(start, rotations, addresses, signs):
    """Signed phase slots. Address -1 bypasses the call.

    Each column of start is the initialized image of a memory basis vector.
    Return the actual and the surviving free walk, their two weight matrices
    and the accumulated active weight on the identity-oracle trajectory.
    """
    actual = free = absent = start
    clicks = []
    cost = []
    dummy = []
    for gate, addr in zip(rotations, addresses, strict=True):
        enabled = addr >= 0
        actual, free, absent = gate@actual, gate@free, gate@absent
        clicks.append(free[enabled])
        cost.append(actual[enabled])
        dummy.append(absent[enabled])
        actual[enabled] *= signs[addr[enabled], None]
        free[enabled] = 0

    def gram(stack):
        u = np.vstack(stack)
        return u.conj().T@u

    return actual, free, gram(cost), gram(clicks), gram(dummy)


def effect(p, slots):
    """Contraction independent of the cost or input at test time."""
    return np.linalg.solve(4*np.eye(len(p)) + slots*p, slots*p)


def rotate_flag(ok, N, c, d, h, alpha, phases):
    """Read four rows of the first submask on the successful flag only."""
    def char(mask):
        return np.array([(-1.)**((mask & x).bit_count()) for x in range(N)])

    A, B = char(c), char(d)
    q = (cos(alpha)*np.r_[0, A, h*B]+sin(alpha)*np.r_[0, A, -h*B])/sqrt(2*N)
    assert np.isclose(q@q, 1)
    blank = ok[:, 0]
    enabled = ok@q
    cost = np.zeros(len(ok))
    for phase in phases.T:
        cost += enabled**2
        enabled *= phase
    return 2*h*blank*enabled, cost


def bare(phases, h, m):
    """No message. The first axis skips and the second sees four rows."""
    s = len(phases)
    theta = 1/(m*sqrt(s))
    a = np.ones(phases.shape[:2])
    b = weight = np.zeros_like(a)
    for _ in range(m):
        a, b = cos(theta)*a-sin(theta)*b, sin(theta)*a+cos(theta)*b
        for u in range(4):
            weight = weight+b*b
            b = b*phases[:, :, u]
        b *= h
    assert np.allclose(a*a+b*b, 1)
    return 2*h*a*b, weight
