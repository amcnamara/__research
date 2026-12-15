"""Test disappearing one-qubit advantage and the hard-dimension boundary."""
from itertools import product
from math import sqrt

import numpy as np

from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from counting_nonzero_calls_in_a_parity_word import (
    code, encode, lower, paid_qubit, read, support,
)
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot


def numerical():
    for k in range(2, 13):
        s = 1 << k
        bounds = [paid_qubit(k, t) for t in range(1, k+1)]
        assert (max(bounds) < 1/sqrt(s)) == (k > 2)
        if k <= 4:
            print("qubit", k, *bounds)
        if k <= 10:
            # Equatorial pure states have flat Walsh lengths, all frequencies.
            z = np.array([1j**x.bit_count() for x in range(s)])
            assert np.allclose(abs(z@code(k)), sqrt(s))
        for m in range(2, s+1):
            scale = sqrt(m/s)*min(m/sqrt(s), 1)
            assert lower(k, m) >= scale/400


def scaling():
    # Nonuniform repetitions and a genuinely complex two-dimensional
    # final flat. Upper triangular mixing matters after quotienting.
    V = np.array([[1., 0, 0, 0]]*8 + [[0, 1., 0, 0]]*4 +
                 [[0, 0, 1, z] for z in (1, -1, 1j, -1j)], complex)
    ideals = V/np.linalg.norm(V, axis=1)[:, None]
    V = V@np.array([[1, 0, 0, 0], [1j, 2, 0, 0],
                    [1, 1, 3, 0], [1, 1j, 4, 1j]])
    C = code(4)
    for h in (1, -1):
        incident = support(V, h) > 1.e-9
        assert not incident[C == -h].any()
        left = np.ones(15, bool)
        total = 0
        for a, b, d in ((0, 8, 1), (8, 12, 1), (12, 16, 2)):
            M = b-a
            assert M*(4-(a >= 8)-(a >= 12)) >= (16-a)*d
            U = ideals[a:b]
            assert np.linalg.matrix_rank(U) == d
            assert np.isclose(np.linalg.norm(U.conj().T@U, 'fro')**2, M*M/d)
            cols = left & np.any(incident[a:b], axis=0)
            energies = np.array([np.linalg.norm((U.conj().T*t)@U, 'fro')**2
                                 for t in np.c_[np.ones(M), C[a:b]].T])
            assert np.isclose(energies.sum(), 16*M)
            assert np.all(energies[1:][cols] >= (M/d)**2-1.e-9)
            total += (16-a)*cols.sum()
            left &= ~cols
        assert not incident[:, left].any()
        assert incident.sum() <= total <= 16*16
        print("projected", h, incident.sum(), total)
    assert not np.allclose(V.conj().T@V, np.eye(4)*4)


def signed(k):
    """Extract the actual four sibling phases at every nonzero mask."""
    host = Shift(2, 12, (0,)*7+(1,), k)
    loc = {a: host.n+slot(host.n, c) for c, a in host.banks.items()}

    def terms(u, v):
        return ((16*u, 2+16*u), (48-16*v, 52-16*v), (4048, 4043))

    pairs = [(terms(u, u), terms(v, v ^ j))
             for u, v, j in product(range(4), range(4), (1, 2))]
    rng = np.random.default_rng(631+k)
    C = code(k)
    result = []
    checked = 0
    for signs in C:
        data = (pairs[0],)+tuple(pairs[rng.integers(len(pairs))][::h] for h in signs)
        probe = public_rows(host, data, host.history(1))
        body = probe[0][host.mark:]
        assert probe[1][host.mark:] == body
        offsets = {i: a for i, a, _ in body}
        phases = [[2*offsets.get(loc[j, 0, p, 0, digit, 0], 1)-1
                   for p in (0, 1) for digit in (4, 5)]
                  for j in range(1, len(C))]
        assert np.array_equal(np.prod(phases, axis=1), signs)
        result.append(phases)
        for j, h in enumerate(signs, 1):
            trials = tuple(tuple((i, b+1, b+1) for i, b in enumerate((*host.history(j), x)))
                           + body for x in (0, 1))
            if j in (1, len(C)-1):
                assert trials == public_rows(host, data, host.history(j))
            answers = list(host.receive(trials, j))
            assert [b for b, *_ in answers] == [int(h < 0)]*2
            checked += len(answers)
    print("physical", k, host.n, checked, flush=True)
    return np.array(result)


def split_check(k, N, T, phases):
    psi = encode(k, N, T)
    C = code(k)
    assert np.allclose((psi*psi).sum(axis=1), 1)
    for h in (-1, 1):
        P = support(psi, h)
        assert not (P[C != h] > 1.e-9).any()
        D = np.linalg.matrix_rank(psi)
        density = np.count_nonzero(P > 1.e-9)
        assert density <= len(C)*D**2 and P.sum() <= len(C)*(D-1)+1.e-9
        gain = 0.
        count = 0
        for j in range(1, T*N*N):
            c, d = j % N, j//N % N
            if not c or not d:
                continue
            a, weights = read(psi, N, T, j, h, phases[:, c-1, :])
            y = C[:, j-1]
            assert np.allclose(weights, (y == h)/N)
            assert np.all(P[y == h, j-1] > 0)
            late = (a*y).mean()
            passive = np.linalg.norm((psi.T*y)@psi, 'nuc')/len(y)
            assert np.isclose(passive, 1/(4*N))
            assert np.isclose(late, sqrt(3/N)/4)
            count += 1
            gain += late-passive
        assert count == T*(N-1)**2
        print("split", k, N, T, h, D, density, count, gain/C.shape[1])


if __name__ == "__main__":
    numerical()
    scaling()
    for k in (3, 4, 5, 6):
        phases = signed(k)
        split_check(k, 2, 1, phases)
        if k >= 4:
            split_check(k, 4, 1 << (k-4), phases)
        if k == 6:
            split_check(k, 8, 1, phases)
