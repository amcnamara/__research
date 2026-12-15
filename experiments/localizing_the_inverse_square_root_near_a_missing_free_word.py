"""A local inverse square root at missing words of the public clause span.

The circuit check starts at the translated first neighbor. The preceding
masked computation and the verifier of every output have separate replays.
The d-dimensional radial controls use the exact hypercube adjacency.
"""
from math import cosh, log, sqrt, tanh

import numpy as np

from erasing_a_neighbor_direction_with_the_public_source_verifier import (
    BETA, CH, D, N, UNITS, blocks, chart, conditional, lifts, source)
from returning_from_the_neighbors_of_a_public_cubic_solution import tilted


def root(G, b):
    e, u = np.linalg.eigh(G)
    assert e.min() > 0
    return u@((u.T@b)/np.sqrt(e))


def packet(G, b, stop):
    u = root(G[:stop, :stop], b[:stop])
    return u/np.linalg.norm(u)


def local_test(body, distance):
    delta = (1 << distance)-1
    rows, b, words = chart(delta, False)
    centers, _ = lifts(body, words, False)
    _, P, use, Z, flips = blocks(body, rows, b, words)
    assert centers[0] ^ centers[1] == delta
    M = tilted(D, -BETA)
    G = M.T@M
    assert np.linalg.norm(P.T@P - np.eye(len(use))) < 1.e-9
    gamma = 1-(1+tanh(BETA/2)**2)**(-D)
    H = []
    for radius in (1, 2):
        offsets = sorted((z for z in range(1, N) if z.bit_count() <= radius),
                         key=lambda z: (z.bit_count(), z))
        coeff = packet(G[np.ix_(offsets, offsets)], M[offsets, 0], len(offsets))
        r = 1 << (len(offsets)-1).bit_length()
        # Two columns can equally carry arbitrary additional quantum work.
        out = np.zeros((N, 2, r), complex)
        scatter = np.zeros_like(out)
        for j, z in enumerate(offsets):
            steps = ([k for k in UNITS[1:] if k & z] + ([] if z & 1 else [1]))
            curr = 1
            step = np.stack([P[:, use.index(i ^ curr)] for i in centers], axis=1)
            ok = True
            for k in steps:
                curr ^= k
                if curr == delta:
                    ok = False
                step = flips[k.bit_length()-1]@step
            assert curr == z
            out[:, :, j] = step*coeff[j]
            for i, c in enumerate(centers):
                col = P[:, use.index(c ^ z)]
                if ok:
                    assert np.linalg.norm(step[:, i]-col) < 1.e-8
                scatter[:, i, 0] += coeff[j]*col

        def erase(a):
            for j, z in enumerate(offsets):
                truth = [int(body.verified(words[y ^ z])) for y in range(N)]
                check = np.einsum('p,pxy->xy', CH@truth/N, Z)
                a = conditional(a, check, j)
            return a

        raw = erase(out)
        assert np.linalg.norm(erase(raw)-out) < 1.e-8
        leak = np.linalg.norm(raw[:, :, 1:])
        if distance > 2*radius:
            assert np.linalg.norm(raw-scatter) < 1.e-8
        else:
            assert leak > .01  # two centers explain the same address
        C = raw[centers, :, 0]
        H.append(np.linalg.norm(C - sqrt(gamma)*np.eye(2), 2))
        print("distance", distance, "radius", radius, "min %.9f cap %.9f leak %.9f" %
              (np.linalg.svd(C, compute_uv=False).min()**2, gamma, leak))
    if distance == D:
        assert H[1] < H[0]
    print("scaled identity errors", *(round(x, 8) for x in H))


def weighted_paths():
    # Compare the full and restricted products directly on arbitrary
    # nonsymmetric missing sets. Count all omitted paths by weighted length.
    d = 7
    m = 1 << d
    n = 11
    beta = log(n)/n
    t = tanh(beta)
    r = t*sqrt(d)
    B = tilted(d, -beta)
    G = B.T@B
    dist = np.array([[int(i ^ j).bit_count() for i in range(m)] for j in range(m)])
    assert np.max(abs(G-(-t)**dist)) < 1.e-12
    full = dist[:, 0]
    rng = np.random.default_rng(19988)
    big = (1/sqrt(d))**dist
    best, worst = 0., 0.
    trials = 0
    for L in (1, 2, 3):
        low = (0 < full) & (full <= L)
        for _ in range(11):
            keep = low | ((full > L) & (rng.random(m) < .5))
            A = G-np.eye(m)
            x, y = B[:, 0]*low, B[:, 0]*keep
            v = big[:, 0]
            for j in range(6):
                diff = abs(x-y)
                assert np.min(r**(L+1)*v-diff) > -1.e-11
                assert np.min(r**(j+1)*v-abs(y)) > -1.e-11
                assert np.linalg.norm(diff) <= r**(L+1)*np.linalg.norm(v)+1.e-11
                best = max(best, (diff/(r**(L+1)*v)).max())
                x, y, v = (A@x)*low, (A@y)*keep, big@v
                trials += 1
            a, b = [root(G[np.ix_(s, s)], B[s, 0]) for s in (low, keep)]
            ratio = np.linalg.norm(a-b[low[keep]])
            worst = max(worst, ratio)
    print("weighted", trials, "max ratio %.9f retained root discrepancy %.9f" %
          (best, worst))


def radial(d):
    # For an isolated missing word, compute the conditional endpoint
    # overlap on all Hamming layers without representing 2**d amplitudes.
    n = d
    beta = log(n)/n
    j = np.arange(d)
    w = np.sqrt((j+1)*(d-j))
    a = np.diag(w, 1)+np.diag(w, -1)
    eig, vec = np.linalg.eigh(a)
    D0 = (vec*np.exp(-.5*(beta*eig+d*log(cosh(beta)))))@vec.T
    V = D0[:, 1:]
    G = V.T@V
    b = V[0, :]
    gamma = 1-(1+tanh(beta/2)**2)**(-d)
    whole = root(G, b)
    assert abs(whole@whole-gamma) < 1.e-10
    losses = []
    for L in (1, 2, 3, 4, 6):
        packet0 = packet(G, b, L)
        score = (whole[:L]@packet0)**2
        assert score <= gamma + 1.e-10
        losses.append(1-score/gamma)
    assert losses[-1] < losses[0]
    print("radial", d, "cap %.10f relative loss" % gamma,
          *(("%.5g" % x if x >= 1.e-9 else "<1e-9") for x in losses))


if __name__ == "__main__":
    weighted_paths()
    m = source()
    for gap in (5, 3):
        local_test(m, gap)
    for dimension in (8, 32, 128, 512):
        radial(dimension)
