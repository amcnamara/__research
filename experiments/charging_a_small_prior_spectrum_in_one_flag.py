"""Weighted collision audit for a Schmidt tail and one transmitted bit."""
from math import sqrt

import numpy as np

from the_price_of_hidden_word_parities import code


def star(a):
    return a.conj().swapaxes(-1, -2)


def f2(a):
    return np.sum(abs(a)**2, axis=(-2, -1))


def sub(U, eps=1.e-10):
    if min(U.shape) == 0:
        return np.zeros((len(U), len(U)))
    A, z, _ = np.linalg.svd(U, full_matrices=False)
    return A[:, z > eps]@star(A[:, z > eps])


def parallel(A, C):
    """C is strictly positive. A may be singular."""
    return C-C@np.linalg.solve(A+C, C)


def block(a, b):
    n = len(a)
    eye = np.eye(n)
    return np.block([[a, 0*eye], [0*eye, b]])


def check(rho1, prior, R, delta, h):
    """Inputs are unnormalized success matrices per word, and the prior.

    Test all read-initiation supports on the full file without truncating
    the actual receiver states. Numerical instances are well separated.
    """
    s, n, _ = rho1.shape
    k = s.bit_length()-1
    assert 2**k == s and h in (1, -1) and .0 < delta <= 1
    assert np.isclose(np.trace(prior), 1) and 0 < R <= n
    Y = code(k)
    sigma = block(prior, prior)
    e, U = np.linalg.eigh(prior)
    assert e.min() > -1.e-10
    tail = e[:-R].sum()
    tau = (U[:, :-R]*e[:-R])@star(U[:, :-R])
    rho = np.stack([block(a, prior-a) for a in rho1])
    assert np.linalg.eigvalsh(rho).min() >= -1.e-10
    w, B = np.linalg.eigh(rho.mean(axis=0))
    B, w = B[:, w > 1.e-12], w[w > 1.e-12]
    I = np.eye(len(w))
    sigma = star(B)@sigma@B
    rho = star(B)@rho@B
    inverse = np.diag(w**(-.25))
    M = np.diag(np.sqrt(w))
    A = inverse@rho@inverse
    assert np.allclose(A.mean(axis=0), M)
    assert f2(A).mean() <= 2+1.e-8
    T = inverse@sigma@inverse
    T0 = inverse@star(B)@block(tau, tau)@B@inverse
    top = inverse@star(B)@np.kron(np.eye(2), U[:, -R:])
    P = np.zeros_like(sigma)
    for t in range(2*k):
        band = ((w > 2.**(-t-1)) & (w <= 2.**(-t)))
        P += sub(top*band[:, None])
    L = np.diag((w <= s**-2).astype(float))
    F = I-P-L
    D = int(round(np.trace(P).real))
    assert D <= 4*k*R
    assert np.allclose(P@P, P) and np.allclose(F@top, 0, atol=1.e-7)
    eh = f2(F@A@F).mean()
    assert eh <= 2*sqrt(2)*tail+1.e-7
    idx = np.flatnonzero(np.diag(L))
    if len(idx):
        cut = np.ix_(idx, idx)
        K = s*M[cut]
        J0, J = parallel(T0[cut], K), parallel(T[cut], K)
        assert np.linalg.eigvalsh(J-J0).min() >= -1.e-8
        assert np.linalg.matrix_rank(J-J0, tol=1.e-7) <= 2*R
        assert np.linalg.eigvalsh(2*J-A[:, idx][:, :, idx]).min() > -1.e-7
    el = f2(L@A@L).mean()
    assert el <= 4*tail+4*R/s+1.e-7
    q = f2((I-P)@A@(I-P)).mean()
    residual = A-P@A@P
    assert q <= min(2, 14*tail+8*R/s)+1.e-7
    assert f2(residual).mean() <= q+2*sqrt(2*q)+1.e-7
    v, W = np.linalg.eigh(P@M@P)
    winv = (W[:, v > 1.e-10]/np.sqrt(v[v > 1.e-10]))@star(W[:, v > 1.e-10])
    normal = winv@A@winv
    assert np.allclose(normal.mean(axis=0), P)
    good = np.trace(normal, axis1=1, axis2=2).real <= D/delta+1.e-7
    assert good.mean() >= 1-delta
    assert np.where(good, f2(normal), 0).mean() <= D*D/delta+1.e-7
    p = []
    head_terms, errors = [], []
    roots = []
    for sign in h*Y.T:
        Rj = I-sub(rho[sign < 0].mean(axis=0), 1.e-11)
        Z = np.diag(w**.25)@Rj@np.diag(w**.25)
        active = np.einsum("sij,ji->s", rho, Rj).real
        assert abs(active[sign < 0]).max() < 1.e-8
        p.append(active.mean())
        z = np.sqrt(np.maximum(0., active))
        roots.append(z.mean())
        assert f2(Z) <= active.mean()+1.e-8
        assert np.trace(Z@P@M@P).real <= sqrt(2)*active.mean()+1.e-8
        weights = (good*sign)[:, None, None]
        H = (weights*normal).mean(axis=0)
        E = (weights*residual).mean(axis=0)
        cap = sqrt(2)*active.mean()*sqrt(f2(H))
        err = abs(np.trace(E@Z))
        assert (good*active).mean() <= cap+err+1.e-7
        head_terms.append(sqrt(max(0., cap)))
        errors.append(err)
    assert sum(p) <= 1+1.e-7
    r = s-1
    head = (2*D*D/(delta*r))**.25
    assert sum(head_terms) <= sqrt(r)*head+1.e-6
    assert sum(errors)**2 <= f2(residual).mean()+1.e-7
    actual = sum(roots)/sqrt(r)
    assert actual <= sqrt(delta)+head+(18*q)**.125+1.e-5
    return D, len(idx), int(sum(~good)), q, actual
