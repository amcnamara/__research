"""Pairwise Gram corrections on a binary code with hidden global phases."""
from itertools import combinations, product
from math import log, log1p, sqrt

import numpy as np


def cutoff(beta):
    if not 0 <= beta <= 1:
        raise ValueError(beta)
    return -log1p(-beta**2/(2*(1+sqrt(1-beta**2))))/log(2)


def mass(code, z):
    return 2*sum(z**int(sum(u != v for u, v in zip(a, b, strict=True)))
                 for a, b in combinations(code, 2))/len(code)


def pair_terms(code, beta, nuisance, c=1.):
    """One direction, one initial qubit. Output in its computational basis.
    Include a phase query only on differing directions of this pair.
    """
    code = np.asarray(code)
    m, k = code.shape
    y = np.array(list(product((0, 1), repeat=k)))
    n = len(y)
    noise = np.tile(y, (m, 1))*int(nuisance)
    sign = np.repeat(code, n, 0)
    label = np.arange(m).repeat(n)
    channel = ((1+beta)/2, (1-beta)/2)
    probs = np.prod(np.take(channel, code[:, None, :] ^ y[None, :, :]), axis=-1)
    xi = np.sqrt(probs[label])
    b, ob, t = [], [], []
    for i, j in combinations(range(m), 2):
        keep = (label == i) | (label == j)
        hist = xi*keep[:, None]
        for u in np.flatnonzero(code[i] != code[j]):
            # Reciprocal scales vary from one invoked position to the next.
            w = np.where(sign[:, u:u+1], c, 1/c)
            out = hist*(-1)**noise[:, u:u+1]
            b.append(w*hist)
            ob.append(w*out)
            for x in (i, j):
                tag = (label == x)[:, None]
                b.append(tag*w*out)
                ob.append(tag*w*hist)
            hist = out
        ratio = np.ones_like(hist)
        for x, z in ((i, j), (j, i)):
            ratio[label == x] = (probs[z]/probs[x])**.25
        t.append(hist*ratio)
    return xi, label, np.column_stack(b), np.column_stack(ob), np.column_stack(t)


def check_gram(code, beta, nuisance, c):
    x, label, b, ob, t = pair_terms(code, beta, nuisance, c)
    same = label[:, None] == label[None, :]
    cross = (x@x.T-t@t.T)*(~same)
    assert np.max(abs(cross-(b@b.T-ob@ob.T))) < 2.e-12
    cost = np.sum(t*t)/len(t)
    z = sqrt(1-beta**2)
    assert abs(cost-mass(code, z)) < 2.e-12
    overlap = (t@t.T)*(~same)/len(t)
    # The trace-norm witness for the signed residual is a swap on each
    # pair of orthogonal character vectors (when the phases are present).
    norm = np.linalg.norm(overlap, 'nuc')
    if nuisance:
        assert abs(norm-cost) < 2.e-12
    return cost, norm, np.linalg.matrix_rank(overlap, tol=1.e-11), overlap


def categorical(code, G):
    """Compact test with 2 nuisance states for each of two possible signs."""
    code = np.asarray(code)
    m = len(code)
    n = 2**code.shape[1]
    P = np.zeros((m*n, m*n))
    for i, a in enumerate(code):
        for j, b in enumerate(code):
            block = np.eye(1)
            for s, t in zip(a, b, strict=True):
                block = np.kron(block, np.eye(2) if s == t else G if s == 0 else G.T)
            P[i*n:(i+1)*n, j*n:(j+1)*n] = block/m
    val, U = np.linalg.eigh(P)
    assert val[0] > -1.e-10 and val[-1] < 1+1.e-10
    assert np.max(abs(P.sum(axis=1)-1)) < 1.e-10
    C = np.diag(np.arange(m*n) < n).astype(float)
    assert np.max(abs(C@P@C-C/m)) < 1.e-10
    for s in (0., 1., log(m)):
        w = U@(np.exp(s*(val[None, :]-val[:, None])/2)*(U.T@C@U))@U.T
        assert np.linalg.norm(w-C, 2) <= 2*np.expm1(s/2)/sqrt(m)+1.e-10
        # C + P <= (1+1/sqrt(m))I
        assert np.linalg.eigvalsh(C+P)[-1] <= 1+1/sqrt(m)+1.e-10
    return np.linalg.matrix_rank(P)
