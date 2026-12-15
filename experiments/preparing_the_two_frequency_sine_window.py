"""Check the two-frequency preparation and a full finite phase budget on two reports."""

from math import log2, pi, sqrt

import numpy as np


def prepare(w):
    # GHZ on log2(w) controls with a relative phase. Use positive Fourier sign.
    assert w >= 2 and w & (w - 1) == 0
    control = np.zeros(w, complex)
    control[0], control[-1] = 1/sqrt(2), -np.exp(-1j*pi/w)/sqrt(2)
    k = np.arange(w)
    out = np.fft.ifft(control, norm="ortho")
    for j in range(int(log2(w))):
        out[k & (1 << j) != 0] *= np.exp(1j*pi*(1 << j)/w)
    expected = sqrt(2/w) * np.sin((k+.5)*pi/w)
    assert abs(out * (-1j*np.exp(.5j*pi/w)) - expected).max() < 1e-14
    return out


def finite(tau, m):
    b, r = int(8/tau), int(8*m/tau)
    w = b*r
    control = prepare(w)
    k = np.arange(w)
    # Exact rational turns, with repeated phase and a point right on a boundary.
    spectrum = [0, 3, 3, 41, 50, 78, 94, 99]
    common = np.zeros(r)
    for u in spectrum:
        law = abs(np.fft.fft(control * np.exp(2j*pi*k*u/100), norm="ortho"))**2
        assert abs(law.sum() - 1) < 1e-12
        for s in range(r):
            # Grid indices for the half-open bin containing u/100.
            lo = s + ((u*w - 100*s)//(100*r))*r
            p = law[np.arange(lo, lo+r) % w].sum()
            common[s] += p**2/len(spectrum)
    # Both sides, one independent true eigenlabel per position, one shift per play.
    bad = 1 - common**m
    assert bad.mean() <= 2*m*(b*pi/(4*w)+1/r) <= tau/2
    print("m", m, "bins", b, "shared bits", int(log2(r)), "powers per side", m*(w-1),
          "mean %.9f worst %.9f cap %.9f" % (bad.mean(), bad.max(), tau/2))
    assert bad.max() > tau


if __name__ == "__main__":
    for power in range(1, 17):
        prepare(1 << power)
    for width in (2, 4, 8):
        finite(1/16, width)
