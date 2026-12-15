"""Check true and independently sampled coherence on both real erasure signs."""
from math import sqrt

import numpy as np
from mpmath import mp

from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from compressing_two_rare_activation_sectors import compare, costs, qubit, slope
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from the_price_of_hidden_word_parities import code


def physical():
    host = Shift(2, 12, (0,)*7+(1,), 5)
    loc = {a: host.n+slot(host.n, c) for c, a in host.banks.items()}

    def reading(u, v):
        return ((16*u, 2+16*u), (48-16*v, 52-16*v), (4048, 4043))

    C = code(5)
    values = []
    checks = 0
    for m in range(32):
        entries = []
        for j in range(32):
            i, h = (m+7*j) % 4, ((m+7*j)//4) % 4
            parts = reading(i, i), reading(h, h ^ (1+((m+j) & 1)))
            entries.append(parts if (j & m).bit_count() % 2 == 0 else parts[::-1])
        both = public_rows(host, entries, host.history(0))
        for j in range(1, 32):
            h = host.history(j)
            trial = tuple(tuple((i, 1+x, 1+x) for i, x in enumerate((*h, b)))
                          +both[b][host.mark:] for b in (0, 1))
            assert [b for b, *_ in host.receive(trial, j)] == [int(C[m, j-1] < 0)]*2
            checks += 2
        phases = {}
        for b in (0, 1):
            offsets = {i: t for i, t, _ in both[b][host.mark:]}
            # Use arm one. Its parity is the complement, so toggle the
            # target on one of the four calls in each digit group.
            phases[b] = [((int(offsets.get(loc[1 << i, 1, p, 0, d, 0], 1) == 0)
                           ^ int((p, d) == (0, 4))) << i)
                         for i in range(5) for p in (0, 1) for d in (4, 5)]
        assert phases[0] == phases[1]
        values.append(phases[1])
    assert checks == 1984
    print("signed extensions", checks, "names", host.n, "slots", len(values[0]))
    return C, np.array(values)


def phase_erasure(C, values):
    s = len(C)
    # A pure state with the word label in the live sector. Compare
    # its off-diagonal before and after applying a payload-dependent
    # unitary to the active sector of both inputs.
    for exponent in (15, 16, 24):
        p = 2.**-exponent
        c = sqrt(p*(1-p))
        with mp.workdps(80):
            beta, _, _, expected = map(float, costs(5, exponent))
        for sign in (-1, 1):
            slopes = []
            for y in C.T*sign:
                plus = np.flatnonzero(y > 0)
                true = np.eye(s)*sqrt(p)
                # Prepare the independent positive-label mixture.
                active = np.zeros((s, s))
                active[:, plus] = true[:, plus]
                base = np.repeat(active[plus].mean(axis=0)[None, :], s, axis=0)
                energy = np.zeros(s)
                for toggle in values.T:
                    index = toggle[:, None] ^ np.arange(s)
                    energy += np.sum(active**2, axis=1)
                    active[:] = np.take_along_axis(active, index, axis=1)
                    base[:] = np.take_along_axis(base, index, axis=1)
                assert np.all(energy[y < 0] == 0)
                assert np.allclose(energy[y > 0], 20*p)
                assert np.allclose(active[y > 0, 0], sqrt(p))
                assert np.allclose(base[y > 0, 0], sqrt(p)/16)
                outputs = (sqrt(1-p)+active[:, 0])**2-1
                assert np.isclose(np.mean(y*outputs), beta)
                # 'base' holds averaged amplitudes only for the linear
                # cross term. Its squared norm is not the reference mass.
                a = sqrt(1-p)*np.mean(active[plus, 0])
                d = sqrt(1-p)*np.mean(base[plus, 0])
                assert np.allclose([a, d], [c, c/16])
                with mp.workdps(55):
                    # Evaluate the pure state using exact p and avoid a
                    # round-off induced eigenvalue outside its support.
                    z = mp.sqrt(mp.mpf(p)*(1-p))
                    assert abs(float(qubit(p, z, z/16))-expected) < 1.e-15
                slopes.append(a-d)
            assert len(slopes) == 31 and np.allclose(slopes, 15*c/16)
            print("erasure", sign, exponent, beta, slopes[0], 20*p)
            # Average the active projections. Omit the exceptional zero
            # word and check both scales of the common-sector contraction.
            fraction = np.mean(C*sign > 0, axis=1)
            assert fraction[0] == int(sign == 1)
            assert np.allclose(fraction[1:], (15 if sign == 1 else 16)/31)


def qubits():
    # Independent complex directions, no common lower bound on rank
    # or on the smallest nonzero population.
    rng = np.random.default_rng(8401)
    for q in (.5, .25, 2.**-8, 2.**-24):
        def sample():
            z = np.exp(1j*rng.normal())*rng.uniform(.05, .95)*sqrt(q*(1-q))
            return np.array([[1-q, z], [z.conjugate(), q]]), z

        def logm(x):
            a, v = np.linalg.eigh(x)
            return (v*np.log2(a))@v.conj().T

        ratios = []
        for _ in range(64):
            x, z = sample()
            y, w = sample()
            div = np.trace(x@(logm(x)-logm(y))).real
            low = float(slope(q))*abs(z-w)**2
            assert div+1.e-13 >= low > 0
            ratios.append(div/low)
        print("qubit", q, min(ratios), max(ratios))
    # Taking a diagonal reference on identical coherent inputs
    # would turn zero divergence into a false positive.
    c = mp.mpf(".1")
    assert qubit(.5, c, c) == 0 < qubit(.5, c, 0)


if __name__ == "__main__":
    compare()
    qubits()
    phase_erasure(*physical())
