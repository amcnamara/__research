"""One crossing at an omitted SAT pivot, with full-scope score readout.

The two retained stars overlap at bit u. All sites except x,u separate
into private leaves. Their parity classes give an invariant subspace for
the continuous Hamiltonians, with multiplicities 58 and 59.
"""
from collections import Counter
from itertools import product
from math import pi

import numpy as np

from which_record_survives_a_second_signed_sat_walk import HOT, COLD
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from writing_a_public_sat_word_after_a_local_walk_rejection import (
    ordinary_rows, optimal_word, print_native, odd_target,
)


WORDS = np.arange(16)
A = list(range(1, 61))
B = [-2, *range(61, 120)]
C = [-1, *range(120, 179)]
OLD = ordinary_rows(list(enumerate((A, B, C))))
I = np.eye(16)
E = (((WORDS & 1) ^ ((WORDS >> 1) & 1) ^ ((WORDS >> 2) & 1) ^ 1)
     + (((WORDS >> 1) & 1) ^ (WORDS >> 3)))


def prices(slots, x, u, parity):
    fixed = {1: x, 2: u}
    states = Counter({(0, 0, 0): 1})
    for j, (a, b) in enumerate(zip(slots[::2], slots[1::2])):
        inc = Counter()
        for v, w in product(range(2), repeat=2):
            if fixed.get(abs(a), v) != v or fixed.get(abs(b), w) != w:
                continue
            f = (v == (a < 0) and w == (b < 0))
            bit = (v*(abs(a) > 2)) ^ (w*(abs(b) > 2))
            for (left, right, r), n in states.items():
                inc[left+int(j < 15 and f), right+int(j >= 15 and f), r ^ bit] += n
        states = inc
    result = Counter()
    for (l, r, k), v in states.items():
        if parity is None or parity == k:
            result[min(l, r)] += v
    return result


def full_law():
    law = np.zeros((16, 46))
    for j in WORDS:
        x, u, a, b = (int(j >> i & 1) for i in range(4))
        counts = [prices(v, x, u, k) for v, k in ((A, a), (B, b), (C, None))]
        assert [sum(c.values()) for c in counts] == [1 << i for i in (57, 58, 59)]
        for (i, f), (l, g), (k, h) in product(*(c.items() for c in counts)):
            law[j, i+l+k] += f*g*h/2**174
    assert np.max(abs(law.sum(axis=1)-1)) < 1e-13
    return law


def check_native():
    assert odd_target(OLD, [179, 180, 181]) & 3 == 1
    for decorated in (False, True):
        blocks = print_native(OLD, decorated)[2]
        printed = [r for packet in blocks for r in packet]
        assert len(printed) == 90*(25 if decorated else 19)
        actual = []
        for v in range(16):
            x, u, a, b = (v >> i & 1 for i in range(4))
            for fill in (0, 1):
                sites = dict.fromkeys(range(1, 179), fill)
                sites[1], sites[2], sites[3], sites[61] = x, u, a ^ fill, b
                # A positive partner 120 is false. Give C exactly 2+x
                # vulnerable pairs on the first bank and 5 on the second.
                sites[120] = 0
                for i in range(1, 30):
                    for r in C[2*i:2*i+2]:
                        sites[r] = int(i > 2 and not 15 <= i < 20)
                raw = optimal_word(OLD, sites)
                full = lift_named_word(OLD, raw, decorated)
                assert loss(OLD[60:], raw) == 2+x
                paid = loss(OLD, raw)
                assert paid == loss(printed, full)
                actual.append(paid)
        assert min(actual) <= 8 < max(actual)
        print('native layout, clauses, checks and extrema', decorated, len(printed),
              len(actual), min(actual), max(actual))


def bath(w):
    mass = w**E
    terms = []
    for k, n in enumerate((1, 1, 58, 59)):
        y = WORDS ^ (1 << k)
        b = np.zeros_like(I)
        b[WORDS, WORDS] = mass/(mass+mass[y])
        b[WORDS, y] = np.sqrt(mass*mass[y])/(mass+mass[y])
        assert np.max(abs(b@b-b)) < 1e-14
        terms.append(n*(I-b))
    hx, hu, ha, hb = terms
    return hx+ha+hb, hu


def expi(h, t):
    e, v = np.linalg.eigh(h)
    return (v*np.exp(1j*t*e))@v.T


def check():
    check_native()
    law = full_law()
    psi = np.sqrt(HOT**E)
    psi = psi/np.linalg.norm(psi) * np.exp((1j*pi/4)*E)
    F = np.diag(2.+(WORDS & 1))
    expectation = lambda q, f: np.vdot(q, f@q).real
    for w in (HOT, COLD):
        cut, crossing = bath(w)
        assert np.max(abs(F@crossing-crossing@F)) < 1e-14
        for t in (.01, .91, 4.):
            m, m0 = expi(cut+crossing, t), expi(cut, t)
            full = m.conj().T@F@m
            pulled = m0.conj().T@F@m0
            comm = np.linalg.norm(crossing@pulled-pulled@crossing, ord=2)
            gap = np.linalg.norm(full-pulled, ord=2)
            assert comm > gap*0.5 > 1e-7
            assert abs(expectation(psi, full)-2.5) < 1e-11
            total = []
            words = []
            for op in (m, m0):
                words.append(abs(op@psi)**2)
                forward = words[-1]@law
                backward = np.array([expectation(psi, op.conj().T@np.diag(f)@op)
                                     for f in law.T])
                assert np.max(abs(forward-backward)) < 1e-12
                total.append(forward[:9].sum())
            tv = abs(words[0]-words[1]).sum()/2
            assert tv > 1e-9
            print('cold, time, commutator, pulled gap, word TV, native pass and cut',
                  w == COLD, t, *(round(v, 12) for v in (comm, gap, tv, *total)))

    # In the interaction picture the whole score X is pulled by the
    # decoupled dynamics. Check each tilted boundary interaction.
    cut, crossing = bath(COLD)
    T = .91
    f0 = expi(cut, T)
    x = f0.conj().T@F@f0
    lam = .12
    d = np.diag(np.exp(-lam*np.diag(F)))
    D = f0.conj().T@d@f0
    W = np.eye(16, dtype=complex)
    # Compare interaction and original pictures over equal increments.
    for j in range(17):
        t = j*T/17
        a = expi(cut, t)
        b = a.conj().T@crossing@a
        comm = np.linalg.norm(x@b-b@x, ord=2)
        tilted = D@b@np.linalg.inv(D)-b
        assert np.linalg.norm(tilted, ord=2) <= 2*np.expm1(lam)*comm+1e-11
        W = expi(cut, t+T/17).conj().T@expi(cut+crossing, T/17)@a@W
    assert np.linalg.norm(f0@W-expi(cut+crossing, T)) < 1e-10
    print('interaction increments and scores', 17, law.size)


if __name__ == '__main__':
    check()
