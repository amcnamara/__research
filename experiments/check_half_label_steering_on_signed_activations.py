"""Verify the failure block, budget and signed siblings under all rotations."""
from math import sqrt

import numpy as np

from check_parity_calls_on_small_subspaces import signed
from counting_nonzero_calls_in_a_parity_word import read, support
from hard_dimension_from_the_active_projections import controlled_qubit
from limited_prior_rank_for_one_classical_flag import alphabet, flag, rotate, scores
from the_price_of_hidden_word_parities import code


def scale_test():
    count = 0
    for k in range(2, 61):
        s = 1 << k
        for rank in range(5, 1025):
            N = alphabet(k, rank)
            free, added, paid = scores(k, N)
            assert 2*N+1 <= rank
            assert free < 2/(s-1)
            assert paid <= 1/(2*(s-1))
            assert added >= min(rank, sqrt(s))/(200*s)
            count += 1
    print("dimensions", count)


def test(k, N, phases):
    s = 1 << k
    C = code(k)
    ok, tau = flag(k, N)
    fail = tau - ok[:, :, None]*ok[:, None, :]
    assert np.allclose((ok*ok).sum(axis=1), .25+1/(8*N))
    assert np.linalg.eigvalsh(fail).min() >= -1.e-12
    assert np.allclose(np.trace(fail, axis1=1, axis2=2), .75-1/(8*N))
    computed = []
    for h in (-1, 1):
        P = support(ok, h)
        terms = []
        for j, sign in enumerate(C.T, 1):
            assert np.linalg.eigvalsh(fail[sign != h].mean(axis=0)).min() > 1.e-11
            F = np.mean(sign[:, None, None]*fail, axis=0)
            H = (ok.T*sign)@ok/s
            assert np.allclose(F, -H)
            d = np.abs(np.linalg.eigvalsh(H)).sum()
            c, e = j % N, j//N % N
            late, paid = d, 0.
            if j >= N*N:
                assert d < 1.e-11
            elif c and e:
                assert np.isclose(d, 1/(8*N*N))
                answer, weight = read(ok, N, 1, j, h, phases[:, c-1])
                assert np.allclose(weight, (sign == h)/(2*N*N))
                late, paid = (answer*sign).mean(), weight[sign == h].mean()
                assert np.isclose(late, sqrt(2)/(8*N))
            else:
                assert np.isclose(d, (2*sqrt(4*N*N+2)+N-2)/(16*N*N))
            terms.append((2*d, late-d, paid))
        got = np.array(terms).mean(axis=0)
        assert np.allclose(got, scores(k, N))
        assert np.count_nonzero(P > 1.e-9) <= s*(1+2*N)**2
        computed.append(got)
    assert np.allclose(*computed)
    print("prior", s, 2*N+1, *computed[0])


def rank_two(k, phases):
    """Both outcomes of one projective test on a shared Bell pair."""
    C = code(k)
    s = len(C)
    J = np.array([[0., -1.], [1., 0.]])
    for h in (-1, 1):
        psi, axes = controlled_qubit(.6, h)
        for v in psi:
            assert np.allclose(np.outer(v, v)+np.outer(J@v, J@v), np.eye(2))
            assert np.allclose(J.T@(J@v), v)
        states = np.tile(psi, (s//4, 1))
        d = np.linalg.norm((states.T*C[:, 0])@states, 'nuc')/s
        states[:, 1] *= phases[:, 1, :].prod(axis=1)
        late = (np.einsum('ij,ij->i', states@axes[0], states)*C[:, 0]).mean()
        assert np.isclose(d, .64) and np.isclose(late, .8)


def rotations(phases):
    W = np.c_[np.ones(32), code(5)]
    ok, _ = flag(5, 4)
    visited = np.zeros((31, 31), dtype=int)
    bids = np.zeros((2, 31))
    for index in range(1, 32):
        rows, questions, pullback = rotate(5, index)
        assert np.array_equal(W[rows][:, questions], W)
        for j, new in enumerate(questions[1:], 1):
            visited[j-1, new-1] += 1
            if 0 < new < 16 and new % 4 and new//4:
                address = pullback[new % 4]
                assert address not in (0, j)
                for side, h in enumerate((-1, 1)):
                    score, weight = read(ok[rows], 4, 1, new, h, phases[:, address-1])
                    assert np.allclose(weight, (W[:, j] == h)/32)
                    bids[side, j-1] += (score*W[:, j]).mean()-1/128
    assert (visited == 1).all()
    assert np.allclose(bids/31, scores(5, 4)[1])
    print("rotations", visited.sum(), bids[0, 0]/31)


if __name__ == "__main__":
    scale_test()
    for k in range(2, 8):
        if 3 <= k <= 5:
            phases = signed(k)
        else:
            phases = np.ones((1 << k, (1 << k)-1, 4))
            phases[:, :, 3] = code(k)
        for m in range(1, k//2+1):
            test(k, 1 << m, phases)
        rank_two(k, phases)
        if k == 5:
            rotations(phases)
