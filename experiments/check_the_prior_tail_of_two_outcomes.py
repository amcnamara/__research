"""Joint Schmidt and outcome tests with tilted and rare directions."""
from math import sqrt

import numpy as np

from charging_a_small_prior_spectrum_in_one_flag import check, code, star
from limited_prior_rank_for_one_classical_flag import flag
from check_parity_calls_on_small_subspaces import signed
from counting_nonzero_calls_in_a_parity_word import read


def tilted(s):
    axis = np.array([sqrt(s), 1])/sqrt(s+1)
    other = np.array([-1, sqrt(s)])/sqrt(s+1)
    prior = (1-2/s)*np.outer(axis, axis)+2/s*np.outer(other, other)
    omega = np.diag([.5, .5/(s*s)])
    assert np.linalg.eigvalsh(prior-omega).min() > 0
    H = np.diag(np.diag(omega)**.25)
    d = np.linalg.solve(H, axis)
    Q = np.eye(2)-np.outer(d, d)/(d@d)
    blow = np.linalg.norm(H@Q@np.linalg.solve(H, other))**2
    assert np.isclose(blow, (s+1)**2/(4*s))
    return prior, omega, blow


def rare(k):
    s = 1 << k
    H = np.diag([.5, .5])
    # A single atypical column activates all questions.
    ok = np.zeros((s, 2, 2))
    ok[0] = np.diag([.5, 0])
    for h in (-1, 1):
        d, t, bad, q, a = check(ok, H, 2, .25, h)
        assert t == 0 and bad == 1
        if h == 1:
            assert np.isclose(a, sqrt((s-1)*.5)/s)
        print("rare", k, h, d, bad, a)


def varied(k):
    s = 1 << k
    rng = np.random.default_rng(119+k)
    n = 6
    e = np.array([.9, .08, .019, .00098, .000019, .000001])
    T = np.diag(e)
    K = np.diag(np.sqrt(e))
    ok = []
    for i in range(s):
        v = rng.normal(size=(n, 2))+1j*rng.normal(size=(n, 2))
        if i % 2:
            v[0] = 0
        U = np.linalg.qr(v)[0]
        ok.append(K@U@np.diag([.8, .2])@star(U)@K)
    ok = np.stack(ok)
    for h in (1, -1):
        for R in range(1, 7):
            d, l, _, q, actual = check(ok, T, R, .3, h)
            assert l > 0 and 0 <= q <= 2
            if h == 1:
                assert actual > 1.e-5
            if R == 1:
                print("rotated", k, h, d, l, q, actual)


def physical(k):
    data = signed(k)
    s = 1 << k
    N = 1 << (k//2)
    ok, prior = flag(k, N)
    for h in (1, -1):
        # Scale only the tail of the Schmidt vector before steering.
        for leakage in (.5, .04, .0004):
            K = np.diag(np.r_[sqrt(2-2*leakage), np.full(2*N, sqrt(2*leakage))])
            tau = K@prior@K
            state = ok@K
            rho = state[:, :, None]*state[:, None, :]
            audit = check(rho, tau, 1, .3, h)
            answer, paid = read(state, N, 1, 1+N, h, data[:, 0])
            y = code(k)[:, N]
            assert np.allclose(paid, (y == h)*leakage/N**2)
            late = (answer*y).mean()
            passive = np.linalg.norm((state.T*y)@state, 'nuc')/s
            gain = late-passive
            assert np.isclose(gain, sqrt(2*leakage*(1-leakage))/(4*N)-leakage/(4*N*N))
            if h == 1:
                print("signed", k, leakage, audit[:4], gain)


if __name__ == "__main__":
    for k in (6, 12, 24):
        print("unbanded", k, tilted(1 << k)[-1])
    for k in (4, 6):
        s = 1 << k
        T, A, _ = tilted(s)
        for h in (-1, 1):
            print("tilted", k, h, check(np.stack([A]*s), T, 1, .25, h))
        rare(k)
        varied(k)
        # Combine both noncommuting tilted records and a working flag.
        ok, tau = flag(k, 2)
        for h in (-1, 1):
            mixed = np.stack([np.block([[.8*A, np.zeros((2, 5))],
                              [np.zeros((5, 2)), .2*np.outer(v,v)]]) for v in ok])
            prior = np.block([[.8*T, np.zeros((2, 5))], [np.zeros((5, 2)), .2*tau]])
            for rank in (1, 3, 7):
                check(mixed, prior, rank, .5, h)
    for k in (3, 4, 5):
        physical(k)
    print("all controls pass")
