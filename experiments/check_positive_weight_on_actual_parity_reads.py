"""Stress the absorbing comparison and two small positive-weight readers."""
from math import cos, sin, sqrt

import numpy as np

from a_robust_effect_for_cheaper_parity_calls import bare, effect, rotate_flag, walk
from check_parity_calls_on_small_subspaces import signed
from limited_prior_rank_for_one_classical_flag import flag, scores
from the_price_of_hidden_word_parities import code


def positive(m):
    assert np.allclose(m, m.conj().T)
    assert np.linalg.eigvalsh(m).min() >= -1e-10


def operators():
    rng = np.random.default_rng(979)

    def unitary(n):
        return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]

    c = 0
    for t in (1, 4, 13, 49):
        for _ in range(32):
            init = unitary(9)[:, :5]
            paths = [unitary(9) for _ in range(t)]
            # The address can change and the two controls can recombine.
            addr = [rng.permutation([-1]*7+[0, 1]) for _ in range(t)]
            common = None
            for f in ([-1, -1], [1, -1], [-1, 1], [1, 1]):
                U, K, L, P, _ = walk(init, paths, addr, np.array(f))
                assert np.allclose(U.conj().T@U, np.eye(5))
                assert np.allclose(K.conj().T@K+P, np.eye(5))
                if common is not None:
                    assert np.allclose(K, common)
                common = K
                W = effect(P, t)
                D = (U-K).conj().T@(U-K)
                for diff in (4*L-P, t*P-D, 8*W-D, t*L-W, np.eye(5)-W):
                    positive(diff)
                c += 1
    # Identity replacement retains coherence and charges the wrong path.
    m = 200
    th = 1/(4*m)
    R = np.array([[cos(th), -sin(th)], [sin(th), cos(th)]])
    U, K, L, P, dummy = walk(np.array([[1.], [0.]]), [R]*m,
                             [np.array([-1, 0])]*m, np.array([-1]))
    assert np.allclose(U[:, 0], [1, 0])
    assert P[0, 0] <= 4*L[0, 0]
    assert dummy[0, 0] > 26000*L[0, 0]
    print("operator controls", c, "dummy inflation", (dummy/L).item())


def test(k, phases):
    s = 1 << k
    C = code(k)
    N = 1 << (k//2)
    ok, tau = flag(k, N)
    fail = tau-ok[:, :, None]*ok[:, None, :]
    assert np.linalg.eigvalsh(fail).min() > -1.e-11
    alpha = 1/sqrt(N)
    for h in (1, -1):
        rotated = []
        for j, y in enumerate(C.T, 1):
            M = (ok.T*y)@ok/s
            H = np.mean(fail*y[:, None, None], axis=0)
            d = np.linalg.norm(M, 'nuc')
            assert np.allclose(M, -H)
            gain = low = high = 0.
            c, e = j % N, j//N
            if c and 0 < e < N:
                assert c != j
                assert np.isclose(d, 1/(8*N*N))
                out, cost = rotate_flag(ok, N, c, e, h, alpha, phases[:, c-1])
                gain = np.mean(y*out)-d
                low, high = (cost[y == sign].mean() for sign in (-h, h))
                assert np.allclose([gain, low, high],
                                   [(cos(alpha)-sin(alpha))*sqrt(2)/(8*N)-d,
                                    sin(alpha)**2/(2*N*N), cos(alpha)**2/(2*N*N)])
            rotated.append((d+np.linalg.norm(H, 'nuc'), gain, low, high))
        values = np.mean(rotated, axis=0)
        assert np.isclose(values[0], scores(k, N)[0])
        if N >= 4:
            assert values[1] > 0
        print("flag", k, h, *values)
        for m in (1, 2, 7, 20, 200):
            out, cost = bare(phases, h, m)
            t = 1/(m*sqrt(s))
            g = np.mean(C*out)
            low, high = (cost[C == sign].mean() for sign in (-h, h))
            assert np.allclose([g, low, high],
                               [(sin(2*m*t)+(m % 2)*sin(2*t))/2,
                                4*((m+1)//2)*sin(t)**2,
                                4*sum(sin(i*t)**2 for i in range(1, m+1))],
                               atol=1.e-12, rtol=1.e-10)
            if h == 1 and m in (1, 200):
                print("bare", s, 4*m, g*sqrt(s), 4*m*s*low, high)


if __name__ == "__main__":
    operators()
    for k in range(3, 7):
        if k <= 5:
            phases = signed(k)
        else:
            phases = np.ones((1 << k, (1 << k)-1, 4))
            phases[:, :, -1] = code(k)
        test(k, phases)
