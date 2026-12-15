"""Hold the geometric cost fixed as the conditional costs separate."""
from math import pi as half_turn, sin, sqrt

import numpy as np

from a_robust_effect_for_cheaper_parity_calls import rotate_flag, walk
from check_parity_calls_on_small_subspaces import signed
from filtering_a_coherent_bypass_walk import calibration, filtered, trajectories
from limited_prior_rank_for_one_classical_flag import flag, scores
from the_price_of_hidden_word_parities import code


def test_walks():
    rng = np.random.default_rng(64631)

    def basis():
        return np.linalg.qr(rng.normal(size=(11, 11))+1j*rng.normal(size=(11, 11)))[0]

    def check_psd(t):
        assert np.allclose(t.conj().T, t)
        assert np.linalg.eigvalsh(t).min() >= -1.e-9

    count = 0
    for m in (1, 4, 16, 64):
        for _ in range(10):
            initial = basis()[:, :6]
            rotations = [basis() for _ in range(m)]
            addr = [rng.permutation([-1]*8+[0, 1, 2]) for _ in range(m)]
            common = {}
            for i in range(8):
                sign = np.array([1-2*((i >> t) & 1) for t in range(3)])
                U, K, L, abort, _ = walk(initial, rotations, addr, sign)
                for a in (0., .03125, 1., 4., 1024.):
                    F, W, P = filtered(K, a)
                    assert np.allclose(abort, P)
                    assert np.allclose(common.setdefault(a, F), F)
                    D = (U-F).conj().T@(U-F)
                    check_psd(W+L/(1+a)-D)
                    check_psd(4*a*L-W)
                    count += 1
    print("operator bounds", count)


def zero_endpoint(k, N, ph, h, ok, cross):
    """Only a successful, two-half request can start any rotation.

    Recombine the active target with a bypass axis on every round.
    Keep the optimal free read on the unchanged failure block.
    """
    C = code(k)
    old = 1/(8*N*N)
    axis = np.zeros_like(C, dtype=float)
    siblings = np.zeros(len(cross), dtype=int)
    for i in np.flatnonzero(cross):
        c, d = (i+1) % N, (i+1)//N
        A = np.array([(-1.)**((x & c).bit_count()) for x in range(N)])
        B = np.array([(-1.)**((x & d).bit_count()) for x in range(N)])
        axis[:, i] = ok@np.r_[0, A, h*B]/sqrt(2*N)
        siblings[i] = c-1
    assert np.allclose(axis[C != h], 0)
    for m in (1, 16, 2000):
        t = half_turn/(3*m)
        _, b, L, z = trajectories(ph, h, m, t)
        cost = axis**2*(L+4*b*b)
        amp = axis*b
        for u in range(4):
            amp *= ph[:, siblings, u]
        gain = np.mean(h*amp*C)-cross.mean()*old
        assert np.isclose(gain, cross.mean()*(sqrt(1.5)/(8*N)-old))
        assert cost[C != h].max() < 1.e-20
        high = cross.mean()*(sum(sin(i*t)**2 for i in range(1, m+1))+.75)/(2*N*N)
        assert np.isclose(cost[C == h].mean(), high)
        assert 0 < 1-z*z <= m*t*t+1.e-10
        if h == 1 and k == 4:
            print("endpoint", m, gain, high, 1-z*z)


def physical(k):
    s = 1 << k
    C = code(k)
    ph = signed(k)
    N = 1 << (k//2)
    ok, prior = flag(k, N)
    bad = prior-ok[:, :, None]*ok[:, None, :]
    fail = .75-1/(8*N)
    assert np.allclose(np.trace(bad, axis1=1, axis2=2), fail)
    assert np.linalg.eigvalsh(bad).min() > -1.e-11
    cross = np.zeros(s-1, dtype=bool)
    passive = np.zeros(s-1)
    for j, y in enumerate(C.T, 1):
        good = (ok.T*y)@ok/s
        other = np.mean(y[:, None, None]*bad, axis=0)
        assert np.allclose(good, -other)
        passive[j-1] = np.linalg.norm(good, 'nuc')+np.linalg.norm(other, 'nuc')
        cross[j-1] = (j < N*N and j % N and j//N) != 0
    assert np.isclose(passive.mean(), scores(k, N)[0])
    assert np.allclose(passive[cross], 1/(4*N*N))
    pi = cross.mean()
    for h in (-1, 1):
        zero_endpoint(k, N, ph, h, ok, cross)
        paying = (C == h)
        extra = np.zeros_like(C, dtype=float)
        success_cost = np.zeros_like(extra)
        for i in np.flatnonzero(cross):
            c = (i+1) % N
            extra[:, i], success_cost[:, i] = rotate_flag(
                ok, N, c, (i+1)//N, h, 0., ph[:, c-1])
        assert np.allclose(success_cost, paying*cross/(2*N*N))
        for use_flag in (False, True):
            B = pi/(2*N*N) if use_flag else 0.
            f = fail*pi if use_flag else 1.
            advance = pi*(sqrt(2)/(8*N)-1/(4*N*N)) if use_flag else 0.
            for target in (1/s, 1/s**2):
                for m in (1, 2, 7, 64, 2000):
                    t, (low, high) = calibration(target, m, f, B)
                    a, b, L, z = trajectories(ph, h, m, t)
                    assert np.allclose(a*a+b*b, 1)
                    ans = 2*h*a*b
                    if use_flag:
                        acts = success_cost + cross*fail*L
                        gain = np.mean(C*(extra+cross*fail*ans))-passive[cross].mean()*pi
                    else:
                        acts = L
                        gain = np.mean(C*ans)
                    conditional = acts[~paying].mean(), acts[paying].mean()
                    assert np.allclose(conditional, (low, high), rtol=1.e-9, atol=0.)
                    assert low <= high+1.e-10
                    assert np.isclose(gain, advance+f*(sin(2*m*t)+(m % 2)*sin(2*t))/2)
                    assert gain > 0
                    # One and the same penalty on every mask, flag and file.
                    alpha = sqrt((high+low)/(8*low))
                    freq = 1-z*z
                    w = alpha*freq/(1+alpha*freq)
                    dist = (a-z*(1-w))**2+b*b
                    assert np.all(dist <= w+L/(1+alpha)+1.e-10)
                    # On success the enabled direction is fully absorbed.
                    start = success_cost/4 if use_flag else np.zeros_like(L)
                    weights = (alpha/(1+alpha))*start + (fail*cross if use_flag else 1.)*w
                    assert weights[~paying].mean() <= 4*alpha*low+1.e-10
                    assert gain <= 2*np.sqrt(weights).mean()+2*sqrt((high+low)/(2*(1+alpha)))
                    if h == 1 and k == 4 and m in (1, 2000):
                        print("flag" if use_flag else "bare", target, 4*m,
                              low, high, gain*sqrt(s), alpha)


if __name__ == "__main__":
    test_walks()
    for k in (3, 4, 5):
        physical(k)
