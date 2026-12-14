"""One common oracle space throughout, including all unpromised functions."""
from math import comb, sqrt
from random import Random

import numpy as np

from what_two_visible_cubic_labels_can_certify import Source


def low_degree_check(n, p, t, order):
    """Each bit toggles one of two public labels for a given index."""
    rng = np.random.default_rng(673)
    source = Source(3, 1, Random(3))
    # Basis 0 is one fixed failure. Basis 1 + n*i + j holds index i
    # and the valid graph (j,f(j)), also when j is not the oracle reply.
    labels = [(j, source.evaluate(j)) for j in range(n)]
    assert len(set(labels)) == n
    dim = 1+n*n
    bits, rows = np.arange(1 << n)[:, None], np.arange(n)
    responses = rows ^ ((bits >> rows) & 1)
    target = np.zeros((1 << n, dim))
    target[bits, 1+n*rows+responses] = 1/sqrt(n)
    assert len(set(responses[0])) == n
    assert len(set(responses[sum(1 << j for j in range(1,n,2))])) == n//2
    u, v = sqrt(p), sqrt(1-p)-1

    def delta(x, sign):
        c = np.sum(target*x, axis=-1, keepdims=True)
        y = (v*c+sign*u*x[..., :1])*target
        y[..., :1] += v*x[..., :1]-sign*u*c
        return y

    start = np.zeros_like(target, dtype=complex)
    start[:, 0] = 1
    assert np.max(abs(start+delta(start,1)-sqrt(1-p)*start-u*target)) < 1e-14
    direct = start.copy()
    layers = np.zeros((order+1, *start.shape), dtype=complex)
    layers[0] = start
    for j in range(t):
        sign = 1 if j%3 else -1
        direct += delta(direct, sign)
        if order:
            layers[1:] += delta(layers[:-1], sign)
        phase = np.exp(2j*np.pi*rng.random(dim))
        direct = np.fft.fft(direct*phase, axis=-1, norm='ortho')
        layers = np.fft.fft(layers*phase, axis=-1, norm='ortho')
    assert max(abs(np.linalg.norm(direct, axis=1)-1)) < 1e-12
    approx = layers.sum(axis=0)
    err = max(np.linalg.norm(direct-approx, axis=1))
    cap = sum(comb(t, l)*sqrt(2*p)**l for l in range(order+1, t+1))
    assert err <= cap+1e-12
    # Multilinear interpolation coefficients on all Boolean oracle choices.
    vals = approx.copy()
    for i in range(n):
        ids = [j for j in range(1 << n) if (j >> i) & 1]
        vals[ids] -= vals[np.array(ids) ^ (1 << i)]
    ghost = max((np.linalg.norm(v) for j, v in enumerate(vals)
                 if j.bit_count() > 2*order), default=0)
    assert ghost < 1e-11
    print(f'order {order}, max vector error {err:.8g}, cap {cap:.8g}, '
          f'above degree {2*order} below 1e-11')


if __name__ == '__main__':
    for k in (0,1,2,3,6):
        low_degree_check(8, 1/256, 9, k)
