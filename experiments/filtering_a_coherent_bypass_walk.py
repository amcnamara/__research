"""Filter the surviving bypass walk before decoding the same memory."""
from math import pi, sin, sqrt

import numpy as np


def filtered(K, alpha):
    """Free contraction, common loss surrogate and original absorbing loss."""
    eye = np.eye(K.shape[1])
    P = eye-K.conj().T@K
    H = np.linalg.solve(eye+alpha*P, eye)
    return K@H, eye-H, P


def calibration(target, m, f, B):
    """Match a positive geometric mean with m reflections on mass f.

    Only the accumulating side also incurs cost B. The formula counts
    every physical address, even when the final phase cancels.
    """
    if not (target > 0 and m >= 1 and f > 0 and B >= 0):
        raise ValueError

    def weights(theta):
        return (4*f*((m+1)//2)*sin(theta)**2,
                4*f*np.sum(np.sin(theta*np.arange(1, m+1))**2)+B)

    low, high = 0., pi/(2*m)
    if np.prod(weights(high)) < target**2:
        raise ValueError('target too large')
    for _ in range(75):
        t = (low+high)/2
        if np.prod(weights(t)) < target**2:
            low = t
        else:
            high = t
    assert np.isclose(sqrt(np.prod(weights(t))), target, atol=0, rtol=1.e-12)
    return t, weights(t)


def trajectories(phases, h, m, theta):
    """All masks on a signed print, with the reflection on the cheap sign."""
    c, d = np.cos(theta), np.sin(theta)
    a = np.ones(phases.shape[:2])
    b = np.zeros_like(a)
    charge = np.zeros_like(a)
    for _ in range(m):
        a, b = c*a-d*b, c*b+d*a
        for digit in range(4):
            charge += b*b
            b *= phases[:, :, digit]
        b *= h
    # The branch without a single enabled call ends on the first axis.
    return a, b, charge, c**m
