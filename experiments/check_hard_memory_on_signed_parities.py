"""Check retained dimension, prior entanglement and the four controlled phases."""
from itertools import product
from math import sqrt

import numpy as np

from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from hard_dimension_from_the_active_projections import (
    audit, controlled_qubit, fidelity, gap, grouping,
)
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from the_price_of_hidden_word_parities import code


def grouping_costs():
    for k in range(1, 11):
        C = code(k)
        for bits in range(1, k+1):
            size = 1 << bits
            b = gap(C, grouping(k, bits), size)
            z = (size-1)/(len(C)-1)
            assert sqrt(z)/3 <= b <= sqrt(z)+1.e-12
    C = code(5)
    y = np.array([0x4327a86f >> i & 1 for i in range(32)])
    val = gap(C, y, 2)
    assert val == 160/992 and val > .1318321
    print("groupings", 55, "one bit", val)


def memories():
    # A single stored qubit for the tetrahedron. This attains the exact
    # free upper bound for all three nonempty questions.
    pauli = np.array([[[1, 0], [0, -1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]]])
    tet = (np.eye(2)+np.einsum("ij,jab->iab", code(2), pauli)/sqrt(3))/2
    p, budget = audit(2, tet)
    assert abs(p-.5) < 1.e-12 and np.allclose(budget[:, 2], 1/sqrt(3))

    # One qubit sent over prior entanglement. The file sets the first
    # half of a Schmidt pair by the relevant Pauli. The other half
    # alone is completely unchanged.
    X = pauli[1]
    Z = pauli[0]
    for a in (.5, .9, .999):
        E = np.diag([sqrt(a), sqrt(1-a)])
        states = np.array([(U@E).ravel() for U in [np.eye(2), X, Z, X@Z]])
        rho = states[:, :, None]*states[:, None, :].conj()
        assert np.allclose(np.trace(rho.reshape(4, 2, 2, 2, 2), axis1=1, axis2=3), E@E)
        p, values = audit(2, rho)
        assert p <= 1+1.e-12
        if a == .5:
            assert np.allclose(values[:, 2], 1) and np.isclose(p, 1)
        uniform, _ = audit(5, rho[np.arange(32) % 4])
        assert np.isclose(4*p, 32*uniform)
        p5, _ = audit(5, rho[grouping(5, 2)])
        assert 32*p5 <= 4+1.e-10
        if a != .5:
            assert not np.isclose(4*p, 32*p5)
        print("Schmidt", a, p, uniform, p5, values[:, 2])

    # Deliberately unrelated reader states, incl. a common singular
    # dilation and unrelated active directions.
    rng = np.random.default_rng(713)
    count = 0
    for m, rank, _ in product((2, 3, 5, 7), (1, 2, 7), range(8)):
        v = rng.normal(size=(8, m, rank))+1j*rng.normal(size=(8, m, rank))
        v /= np.linalg.norm(v, axis=(1, 2), keepdims=True)
        raw = v@v.swapaxes(1, 2).conj()
        rho = np.pad(raw, ((0, 0), (0, 1), (0, 1)))
        p, values = audit(3, rho)
        assert 8*p <= m+1.e-8
        count += len(values)
    print("other parity budgets", count)


def physical():
    host = Shift(2, 12, (0,)*7+(1,), 2)
    loc = {a: host.n+slot(host.n, c) for c, a in host.banks.items()}

    def reading(u, v):
        return ((16*u, 2+16*u), (48-16*v, 52-16*v), (4048, 4043))

    pairs = [(reading(u, u), reading(v, v ^ j))
             for u, v, j in product(range(4), range(4), (1, 2))]
    C = code(2)
    readings = []
    checks = 0
    for t, x in product(range(32), range(4)):
        data = (pairs[0],)+tuple(pairs[(t+7*j) % 32][::b] for j, b in enumerate(C[x]))
        for j in (1, 2, 3):
            both = public_rows(host, data, host.history(j))
            answers = list(host.receive(both, j))
            assert [b for b, *_ in answers] == [int(C[x, j-1] < 0)]*2
            checks += len(answers)
            if j == 1:
                phases = []
                for trial in both:
                    offsets = {i: a for i, a, _ in trial[host.mark:]}
                    phases.append([2*offsets.get(loc[2, 0, p, 0, d, 0], 1)-1
                                   for p in (0, 1) for d in (4, 5)])
                assert phases[0] == phases[1]
                assert np.prod(phases[0]) == C[x, 1]
                readings.append(phases[0])
    assert checks == 768
    print("signed", host.n, checks)
    return np.array(readings)


def qubit(readings):
    reps = len(readings)//4
    C = np.tile(code(2), (reps, 1))
    for c, orientation in product((.6, (sqrt(33)-1)/8), (-1, 1)):
        psi, Z = controlled_qubit(c, orientation)
        assert np.allclose(Z@Z, np.eye(2))
        initial = psi[:, :, None]*psi[:, None, :]
        p, budgets = audit(2, initial)
        states = np.tile(psi, (reps, 1))
        weights = np.zeros(len(states))
        scores = []
        for j in range(3):
            out = states.copy()
            if j == 0:
                for phase in readings.T:
                    weights += out[:, 1]**2
                    out[:, 1] *= phase
            rho = out[:, :, None]*out[:, None, :]
            plus, minus = [rho[C[:, j] == z].mean(axis=0) for z in (1, -1)]
            assert abs(fidelity(plus, minus)-budgets[j, 1]) < 1.e-7
            scores.append(np.mean(C[:, j]*np.einsum("it,it->i", out@Z[j], out)))
            assert scores[-1]**2 <= 1-(1-budgets[j, 0])**2+1.e-10
        low, high = [weights[C[:, 0] == z*orientation].mean()/3 for z in (-1, 1)]
        assert low == 0 and np.isclose(high, 4*(1-c*c)/3)
        assert np.isclose(np.mean(scores), (1+2*c)*sqrt(1-c*c)/3)
        assert np.mean(scores) > 1/sqrt(3)
        print("qubit", orientation, c, "PGM", p, "gap", np.mean(scores), low, high)


if __name__ == "__main__":
    grouping_costs()
    memories()
    qubit(physical())
