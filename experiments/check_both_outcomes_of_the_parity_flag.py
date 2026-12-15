"""Both sign budgets, complete and dephased responses and a no-signalling check."""
from math import sqrt

import numpy as np

from check_parity_calls_on_small_subspaces import signed
from one_classical_flag_for_every_hidden_parity import erase, rates, signed_mean, steering
from the_price_of_hidden_word_parities import code


def norm(A):
    return np.abs(np.linalg.eigvalsh(A)).sum()


def test(k, phases):
    s = 1 << k
    W = np.c_[np.ones(s), code(k)]
    assert np.allclose(W.T@W, s*np.eye(s))
    assert np.array_equal(np.prod(phases, axis=2), W[:, 1:])
    K, ok, no = steering(s)
    assert np.allclose(K@K, ok[:, :, None]*ok[:, None, :] + no)
    assert np.allclose((ok*ok).sum(axis=1), (s+1)/(4*s))
    assert np.allclose(np.trace(no, axis1=1, axis2=2), 1-(s+1)/(4*s))
    assert np.linalg.eigvalsh(no).min() > -1.e-12
    expected = rates(s)
    for sign in W[:, 1:].T:
        raw = signed_mean(ok, sign)
        fail = np.mean(no*sign[:, None, None], axis=0)
        assert np.allclose(fail, -raw)
        for h in (1, -1):
            if k >= 2:
                assert np.linalg.eigvalsh(no[sign != h].mean(axis=0)).min() > 1.e-12
            out, w = erase(ok, sign, h, phases, W)
            assert np.allclose(w, (sign == h)*(s-1)/(s*s))
            assert np.allclose(out[sign != h, :s+1], ok[sign != h])
            assert np.allclose(out[sign == h], out[sign == h][0])
            assert np.allclose((ok[sign != h]@ok.T), (out[sign != h]@out.T))
            H = signed_mean(out, sign)
            dephase = H.copy()
            dephase[:s+1, s+1:] = 0
            dephase[s+1:, :s+1] = 0
            got = norm(fail) + np.array([norm(raw), norm(H), norm(dephase)])
            assert np.allclose(got, expected, atol=1.e-11, rtol=0)
            # Omitting just the final phase usually spoils the optimum.
            incomplete = phases.copy()
            incomplete[:, :, 3] = 1
            out2, _ = erase(ok, sign, h, incomplete, W)
            assert norm(signed_mean(out2, sign)) <= norm(H)+1.e-10
    print(k, 2*(s-1), "rates", *expected, "gain", expected[1]-expected[0],
          "rescaled", sqrt(s)*(expected[1]-expected[0]), flush=True)


if __name__ == "__main__":
    for k in range(1, 8):
        # Actual signed offsets in the middle sizes, ideal phase truth tables
        # in the two smallest and two largest numerical matrix controls.
        if 3 <= k <= 5:
            phases = signed(k)
        else:
            phases = np.ones((1 << k, (1 << k)-1, 4))
            phases[:, :, -1] = code(k)
        test(k, phases)
    for k in range(1, 61):
        s = 1 << k
        free, late, measured = rates(s)
        assert measured < free < 1.5/s + 1.e-20
        if k > 1:
            assert late > free
    print("one-bit controls passed")
