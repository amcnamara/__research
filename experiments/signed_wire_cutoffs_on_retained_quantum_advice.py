"""Test ordered signed responses after coherent truncation of both sends."""

from itertools import product
from math import e, log, log2, sqrt
from fractions import Fraction

import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import signs, cubes
from true_entropy_of_alternating_wires_after_a_cubic_mask import circuit, h
from checking_joint_advice_against_a_fresh_pair_of_masks import dag


Z = np.diag([1., -1.])


def phase(X, Y):
    return np.einsum("...ij,...kl->...ikjl", X, Y).reshape(*X.shape[:-2], 4, 4)


def state(a, rho):
    return a@rho@dag(a)


def wire(a, rho, mu):
    den = np.einsum("x,xij->ij", mu, state(a, rho)).reshape(2, 2, 2, 2)
    p, u = np.linalg.eigh(np.trace(den, axis1=1, axis2=3))
    assert p[0] > 0 and abs(p.sum()-1) < 1e-13
    return p, u


def gain(L):
    return 1 if L <= 2/log(2) else 2**(L/2)*2/(e*L*log(2))


def traversal(l, r, rho, mu):
    # Left has low bit u, right has high bits v. Transmit qubit A to the
    # right and back, controlling the local gates on the flags.
    U = np.array([np.kron(l[x % 2], np.eye(2)) for x in range(8)])
    V = np.repeat(r, 2, 0)
    W = V @ U
    p, X = wire(U, rho, mu)
    q, Y = wire(W, rho, mu)
    S = h(p[0])+h(q[0])
    L, R, F = [], [], []
    for i, j in product(range(2), repeat=2):
        m = np.kron(np.outer(X[:, i], X[:, i].conj()), np.eye(2))
        n = np.kron(np.outer(Y[:, j], Y[:, j].conj()), np.eye(2))
        F.append(n@V@m@U)
        L.append(np.outer(Y[:, j], X[:, i].conj())@l)
        R.append(np.einsum("i,vijkl,k->vjl", Y[:, j].conj(), r.reshape(4, 2, 2, 2, 2),
                           X[:, i]))
        assert np.allclose(phase(L[-1][np.arange(8) % 2], R[-1][np.arange(8)//2]), F[-1])
    F = np.array(F)
    assert np.allclose(F.sum(0), W)
    cost = -np.log2(np.kron(p, q))
    # The Gram matrix averages over the actual flagged purification.
    G = np.einsum("x,axij,xjk,bxik->ab", mu, F, rho, F.conj())
    assert abs((np.minimum.outer(cost, cost)*G).sum()-S) < 1e-11
    # For one qubit alone the last projector separates histories. The
    # off-diagonal contributions still matter at a repeated last index.
    diag = cost@G.diagonal().real
    A, B = [np.empty((4, 4, m, 2, 2), complex) for m in (2, 4)]
    pairs = np.empty((4, 4, 2), int)
    for i, j, k, t in product(range(2), repeat=4):
        # Backward i,j and forward k,t. Left receives t then i.
        a, b = 2*i+t, 2*k+j
        pairs[a, b] = 2*i+j, 2*k+t
        A[a, b] = dag(L[2*i+j])@Z@L[2*k+t]
        B[a, b] = dag(R[2*i+j])@Z@R[2*k+t]
    return W, F, cost, S, diag, A, B, pairs, np.kron(p, q)


def ordered(t, s, mask, sigma):
    _, _, _, _, _, A, B, _, pa = t
    _, _, _, _, _, C, D, _, pb = s

    def paths(M, N):
        return (M[:, None, :, None]@N[None, :, None, :]).reshape(16, 16, -1, 2, 2)

    X, Y = paths(A, C), paths(B, D)
    for norm in [(dag(X)@X).sum(1), (X@dag(X)).sum(0),
                 (Y@dag(Y)).sum(1), (dag(Y)@Y).sum(0)]:
        assert np.allclose(norm, np.eye(2))
    # Frobenius contraction on the same memory. Reshape raw flags so
    # each row is one left input and each column is one right input.
    T = mask.reshape(4, 2).T
    f = np.einsum("ijkl,abuki,abvlj,uv->ab", sigma.reshape((2,)*4),
                  X, Y, T, optimize=True)/8
    cap = np.linalg.norm(T, ord=2)/sqrt(8)
    assert np.max(abs(f).sum(0)) <= cap+1e-10
    assert np.max(abs(f).sum(1)) <= cap+1e-10
    weight = np.kron(pa, pb)
    assert abs(sum(weight)-1) < 1e-12
    return f, cap, weight


def triangle(t, L, rho, mu):
    W, F, cost, S, _, _, _, pairs, _ = t
    g = np.maximum(0, 1-cost/L)
    T = (F*g[:, None, None, None]).sum(0)
    assert max(np.linalg.norm(T, axis=(1, 2), ord=2)) <= 1+1e-10
    error = np.einsum("x,xii->", mu, state(W-T, rho)).real
    assert L*error <= S+1e-10
    obs = np.kron(Z, Z)
    old = dag(W)@obs@W
    new = dag(T)@obs@T
    change = np.einsum("x,xij,xji->", mu, old-new, rho)
    assert abs(change) <= 2*sqrt(error)+1e-10
    return np.prod(g[pairs], axis=2), new, change.real, L*error/S


def test():
    rng = np.random.default_rng(1618)
    def unit(d):
        return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]
    # A genuinely joint, noncommuting memory, including correlations
    # with the flag law. Positive entries in the conditional law sum to one.
    obs = np.kron(Z,Z)
    masks = signs(8)[:, cubes(3)]
    gates = [(np.array([unit(2) for _ in range(2)]),
              np.array([unit(4) for _ in range(4)])) for _ in masks]
    real = []
    for l, r in gates:
        w = np.array([r[x//2]@np.kron(l[x%2], np.eye(2)) for x in range(8)])
        real.append(dag(w)@obs@w)
    mean = (masks[:, :, None, None]*real).mean(0)
    ev, vec = np.linalg.eigh(mean)
    psi = vec[:, :, -1]
    rho = .93*(psi[:, :, None]*psi.conj()[:, None, :])+.07*np.eye(4)/4
    assert max(np.linalg.norm(a@b-b@a) for a,b in product(rho, repeat=2)) > .5
    mu = np.array([0., 1., 0., .25, 1., .5, 1., 1.])/4.75
    sigma = np.einsum("x,xij->ij", mu, rho)
    beta = np.einsum("x,xij,xji", mu, mean, rho).real
    assert beta > .1
    walk = [traversal(l, r, rho, mu) for l, r in gates]
    entropy = np.mean([t[3] for t in walk])
    diag = np.mean([t[4] for t in walk])
    print("bias %.9f actual entropy %.9f diagonal %.9f" % (beta, entropy, diag))
    assert abs(diag-entropy) > 1e-5
    lengths = [1., 1.5, 2., 3., 4., 7., 12., 50., 200.]
    tables = {(a, b): ordered(walk[a], walk[b], masks[a]*masks[b], sigma)
              for a,b in product(range(8), repeat=2)}
    peak = 0.
    for L in lengths:
        alpha, ops, _, errors = zip(*(triangle(t, L, rho, mu) for t in walk))
        fitted = (masks[:, :, None, None]*ops).mean(0)
        actual = np.einsum("x,xij,xji", mu, fitted, rho).real
        assert abs(actual-beta) <= 2*sqrt(entropy/L)
        peak = max(peak, max(errors))
        total = 0.
        for (a, b), (f, cap, prob) in tables.items():
            c = np.kron(alpha[a], alpha[b])
            assert np.all(c <= gain(L)**4*np.sqrt(np.outer(prob, prob))+1e-12)
            assert max(np.sqrt(np.outer(prob, prob)).ravel()) <= 1
            assert (abs(f)*c).sum() <= cap*gain(L)**4+1e-10
            direct = np.sum(np.trace(sigma@ops[a]@ops[b], axis1=1, axis2=2)
                            *masks[a]*masks[b])/8
            assert abs(direct-(c*f).sum()) < 1e-10
            total += (c*f).sum()/64
        moment = np.trace(sigma@fitted@fitted, axis1=1, axis2=2).mean()
        assert abs(total-moment) < 1e-10
        print("L %.1f score %.9f reference %.10f" % (L, actual, total.real))
    print("max relative cost %.9f evaluations %d" % (peak, 64*256*len(lengths)))


def weak_return():
    # After heralding, prefix masses need not be uniform. The same
    # active path passes out and back. No outcome is measured in transit.
    weights = np.array([0., 1., 0., .25, 1., .5, 1., 1.])/4.75
    for cut in (1, 2):
        marg = weights.reshape(-1, 1 << cut).sum(0)
        for t in (.1, 1.e-3, 1.e-6):
            eps = np.r_[1-t, t*marg[marg>0]]
            freq = -2*np.log2(eps)
            S = eps@freq
            assert abs(S-2*(h(t)-t*sum(a*log2(a) for a in marg if a))) < 1e-13
            for L in (1, 3, 12, 100):
                amps = np.maximum(0, 1-freq/L)
                error = eps@((1-amps)**2)
                # Cross term of the two branches survives the nominal return.
                score = 2*sqrt(t*(1-t))*amps[0]*(eps[1:]@amps[1:])/t
                assert L*error <= S+1e-12
                assert abs(score-2*sqrt(t*(1-t))) <= 2*sqrt(error)+1e-12
                if L == 1:
                    assert score == 0
    print("24 weak returns at true prefix weights")


def wrong_law():
    # The left flag prefix U is uniform. At the sender the advice contains
    # U with probability r and a special symbol otherwise. Send one bit
    # testing equality. Productizing the advice makes it much rarer.
    r, D, L = .01, 1 << 16, 8
    wrong = r/D
    cost = -log2(wrong)
    g = max(0, 1+log2(1-wrong)/L)
    squared = r+(1-r)*(1-g)**2
    assert cost > L and squared*L > 1000*h(wrong)
    print("wrong prior price %.12g actual squared loss %.12g" %
          (h(wrong)/L, squared))


def prices():
    b = 4097
    proposed = Fraction(1, b*b)
    t = Fraction(1, 1+b*b)
    beta = 2*b*t
    rate = Fraction(1, 4096)
    # Noncommuting pure prior.  s=r*(1-2^-(b-12)).
    assert (b-13)*proposed/2 > t*(b//2)/2
    assert 2**26*proposed > 3
    chi = proposed*(b-12+26)
    assert chi < Fraction(245, 1000000)
    y = beta/32
    assert Fraction(1, 2**40) <= y and 2**18*y > 3
    assert (80-18)*y > chi
    total = Fraction(0)
    gain_total = 0.
    for j in range(1, b):
        l = min(j, b-j)
        L = max(Fraction(0), Fraction(l-185, 4))
        if L > 0:
            assert 2*L - Fraction(l-1, 2) + 12 == -80
        total += L
        z = float(L)
        if z >= 2/log(2):
            z += 2*log2(z*(e*log(2)/2))
            assert 4*log2(gain(z)) <= 2*L+1e-10
        gain_total += z
    lower = total/4*(beta*15/16)**2
    gain_lower = gain_total/4*float(beta*15/16)**2
    upper = (b-1)*(2*h(float(t))+b*float(t))
    assert lower > Fraction(4545, 100000)
    assert lower < gain_lower < upper < 1.013
    print("width", b, "sum", total, "lower", lower,
          "certified %.11f with gain %.11f upper %.10f per try %.12g" %
          (float(lower), gain_lower, upper, float(lower*rate)))


if __name__ == "__main__":
    assert circuit(2) > 1
    test()
    weak_return()
    wrong_law()
    prices()
