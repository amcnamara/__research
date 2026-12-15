"""Steer with one classical bit; keep the receiving system on either outcome."""
from math import sqrt

import numpy as np


def rates(s):
    """Full correlation without calls, with erasure, and with a measured call."""
    if s <= 1 or s & (s-1):
        raise ValueError("expected a nontrivial binary word space")
    d = 2*sqrt(s*s+1)+s-2
    v = sqrt(s**3+2.25*s*s+s+1)
    return np.array([2*d, d+v+s/2-1, d+s-1+sqrt(2*s*s+1)])/(4*s*s)


def steering(s):
    """Unnormalized successful columns and residual density matrices.

    The initial Schmidt matrix K is fixed before any file is known. For word
    x, Alice's projective test is (|blank> + |x>)/sqrt(2).
    """
    K = np.diag(np.r_[sqrt(.5), np.ones(s)/sqrt(2*s)])
    tests = np.c_[np.ones(s), np.eye(s)]/sqrt(2)
    ok = tests@K
    no = np.array([K.T@(np.eye(s+1)-np.outer(v, v))@K for v in tests])
    return K, ok, no


def erase(columns, sign, h, phases, walsh):
    """Coherently align all paying success amplitudes.

    The s active label coordinates will be exported to their own block.
    In that block H|x> is multiplied by four individual phase readings
    at each nonzero history in superposition. The zero history skips.
    """
    s = len(sign)
    assert columns.shape == (s, s+1) and phases.shape == (s, s-1, 4)
    U = walsh/sqrt(s)
    active = columns[:, 1:] * (sign == h)[None, :]
    keep = np.c_[columns[:, 0], columns[:, 1:]-active]
    probes = active@U
    weights = np.zeros(s)
    for digit in range(4):
        weights += (abs(probes[:, 1:])**2).sum(axis=1)
        probes[:, 1:] *= phases[:, :, digit]
    return np.c_[keep, probes@U], weights


def signed_mean(columns, sign):
    return (columns.T*sign)@columns.conj()/len(sign)
