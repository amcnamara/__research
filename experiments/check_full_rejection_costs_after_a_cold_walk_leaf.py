"""Rejection clocks and cross terms in conditional lazy-walk measurements."""
from math import sqrt, comb, isqrt
from unittest.mock import patch
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
import writing_a_public_sat_word_after_a_local_walk_rejection as ref


def tester(E, bit, enabled, w):
    # The arc register is one bit, hold or flip.
    n = len(E)
    J = np.eye(2*n)[:, ::2]
    R = np.zeros((2*n, 2*n))
    S = np.zeros_like(R)
    for x in range(n):
        y = x ^ bit
        p = w**E[y]/(2*(w**E[x]+w**E[y])) if enabled(x) else 0.
        R[2*x:2*x+2, 2*x:2*x+2] = [[sqrt(1-p), -sqrt(p)], [sqrt(p), sqrt(1-p)]]
        S[x*2, x*2] = S[2*y+1, 2*x+1] = 1
    T = R.T@S@R@(2*J@J.T-np.eye(2*n))
    Z = T@T@T@J
    assert np.linalg.norm(Z[1::2]) < 1e-12
    K = (J-Z)[::2]/2
    assert np.linalg.norm(K@K-K) < 1e-12 and np.linalg.norm(K-K.T) < 1e-12
    return K


def cross(a, b, n):
    u, v = 1-a*a, 1-b*b
    t = u*v+(a*b)**2
    return a*b*(1+2*u*v*sum(t**i for i in range(n-1)))


def entangled(width, w, n):
    # Order s, data, leaf (s is a correlated, untouched bit).
    E = [(s ^ x ^ y)+width*(s ^ x) for s in range(2) for x in range(2) for y in range(2)]
    old = tester(E, 1, lambda x: not x & 2, w)
    mid = tester(E, 2, lambda x: not x & 1, w)
    new = tester(E, 1, lambda x: bool(x & 2), w)
    I = np.eye(8)
    start = None
    theory = np.array([[.4, -1j*sqrt(.24)], [1j*sqrt(.24), .6]])
    for P, Q in ((old, mid), (mid, new)):
        left = np.array([P[:, 4*s]/np.linalg.norm(P[:, 4*s]) for s in range(2)]) if P is old else right
        col = 0 if Q is mid else 2
        right = np.array([Q[:, 4*s+col]/np.linalg.norm(Q[:, 4*s+col]) for s in range(2)])
        if start is None:
            start = left.T@theory@left
        alpha = np.diag(right@left.T)
        branches = [start]
        out = np.zeros((8, 8), complex)
        for j in range(1, n+1):
            fresh = []
            for rho in branches:
                out += Q@rho@Q
                fail = (I-Q)@rho@(I-Q)
                fresh.extend(K@fail@K for K in (P, I-P))
            branches = fresh
            expected = theory*np.array([[cross(a, b, j) for a in alpha] for b in alpha])
            assert np.linalg.norm(out-right.T@expected@right) < 1e-11
            assert abs(np.trace(start-out-sum(branches))) < 1e-11
        theory = expected
        start = out

    return theory


def endpoint(rows, source, decorated, mapping, names, bits):
    # Force the pivot whenever both other literals fail. Insert an
    # endpoint change at the last true edge of each printed path.
    assignment = {v: bits >> j & 1 for v, j in names.items()}
    for p, x, y in source:
        if all(assignment[abs(w)] == (w < 0) for w in (x, y)):
            assert assignment.setdefault(abs(p), int(p > 0)) == (p > 0)
    for p, x, y in source:
        assignment.setdefault(abs(p), 1)
    last = max(assignment)+1
    assignment[last] = 1
    for row in source:
        flip = max(i for i, t in enumerate(row) if assignment[abs(t)] == (t > 0))
        bit = 1
        for i in range(3):
            assignment[last+1] = bit ^ (i == flip)
            assignment[last+2] = 1
            assignment[last+3] = 0
            if decorated:
                assignment[last+4] = 1-bit
            bit = assignment[last+1]
            last += 3+decorated
        assert bit == 0
        last += 1
        assignment[last] = 1
    full = {abs(k): assignment[j] ^ (k < 0) for j, k in mapping.items()}
    assert not sum(all(full[abs(v)] == (v < 0) for v in row) for row in rows)
    return len(full)


def printed(decorated):
    table = []
    load = ref.recover_printed_junctions

    def observe(rows):
        source, kind, mapping = load(rows)
        table.append((rows, source, kind, mapping))
        return source, kind, mapping
    with patch.object(ref, 'recover_printed_junctions', observe):
        job = ref.printed(decorated)
    A, B, miss, leaf, source, names, answer = job
    assert A | leaf == (1 << 61)-1 and A ^ B == leaf | miss
    assert (A & leaf) == (B & miss) == 0 and leaf.bit_count() == miss.bit_count() == 1
    ((rows, _, kind, mapping),) = table
    assert kind == decorated
    roles = [i for i in range(61) if A >> i & 1]
    idx = roles.index(miss.bit_length()-1)
    totals = [endpoint(rows, source, decorated, mapping, names, y) for y in (answer, answer ^ leaf)]
    print('direct lift, sites, original rows, data before omitted', totals, len(rows), idx, flush=True)
    return job, idx


def dec(f):
    return D(f.numerator)/f.denominator


def attempt(q, k, upper):
    # Compute the geometric tail with the opposite directed rounding.
    assert 0 < q < 1 and k >= 1
    with localcontext(rounding=ROUND_FLOOR if upper else ROUND_CEILING):
        r = dec(q*q+(1-q)*(1-q))
        out = D(1)
        for i in bin(k-1)[2:]:
            out *= out
            if i == '1':
                out *= r
    h = F(out)
    return dec(1-(1-q)*h), dec(1+(1-h)/q)


def weighted(pre, damaged, k, upper):
    # Condition on the Hamming weights of the ordinary data fields
    # before/after the omitted position and on the omitted bit.
    with localcontext(prec=373, Emin=-400, rounding=ROUND_CEILING if upper else ROUND_FLOOR):
        w = ref.COLD
        def energy(a): return damaged if a == 0 else 63-damaged

        def then(left, right):
            p, c = left
            r, d = right
            return p*r, c+p*d

        @lru_cache(None)
        def flip(a, b, ordinary):
            c, d = 1-a, b ^ ordinary
            u = w**(energy(a)+b)
            v = w**(energy(c)+d)
            q0 = w**(1-b)*v/((1+w)*(u+v))
            q1 = w**(1-d)*u/((1+w)*(u+v))
            return then(attempt(q0, k, upper), attempt(q1, k, upper))
        empty = (D(1), D(0))

        @lru_cache(None)
        def part(i):
            if not i:
                return empty
            return then(flip(i & 1, i & 1, 1), part(i-1))
        law = ref.HOT
        z = (law**energy(0)+law**energy(1))*(1 << 59)
        p = c = D(0)
        count = 0
        for i in range(pre+1):
            for j in range(60-pre):
                mult = comb(pre, i)*comb(59-pre, j)
                for flag in range(2):
                    count += mult
                    old = dec(mult*law**energy((i+j+flag) & 1)/z)
                    if not flag:
                        s, t = part(i+j)
                    else:
                        # The first run starts with j more ordinary flips
                        # still outstanding, then one omitted flip.
                        start = empty
                        for r in range(i+j, j, -1):
                            start = then(start, flip((r+1) & 1, r & 1, 1))
                        mid = flip(1-j % 2, j % 2, 0)
                        s, t = then(then(start, mid), part(j))
                    p += s*old
                    c += t*old
        assert count == 1 << 60
        return F(p), F(c)


def audit(job, pre, damaged, k):
    p, c = weighted(pre, damaged, k, False)
    q, d = weighted(pre, damaged, k, True)
    assert p <= q and c <= d and q-p < F(1, 10**85) and d-c < F(1, 10**80)
    a, b = ref.all_branches(*job, damaged, k)
    assert a <= q and b >= p
    return p, q, c, d


def triggered():
    # A positive rational interval without subtracting close square roots.
    a, b = ref.HOT, ref.COLD
    s = 1 << 136

    def bound(x):
        v = isqrt((s*s*x.numerator)//x.denominator)
        return F(v, s), F(v+1, s)
    lo1, hi1 = bound(a)
    lo2, hi2 = bound(b)
    def mass(v): return (a-b)**2/((1+a)*(1+b)*v*v)
    return mass(hi1+hi2), mass(lo1+lo2)


def clock(decorated):
    job, pre = printed(decorated)
    assert pre == (43 if decorated else 47)
    left, right = triggered()
    assert F(10179, 10**12) < left <= right < F(10180, 10**12)
    for damage, exponent in ((0, 354), (31, 17)):
        for cap in (1, 10**6, 1 << 400):
            p, q, c, d = audit(job, pre, damage, cap)
            if cap == 1 << 400:
                assert p > 1-F(1, 10**25)
                if damage:
                    assert 14*10**5 < c <= d < 16*10**5
                else:
                    assert 27*10**106 < c <= d < 30*10**106
            print('cap', str(cap) if cap <= 10**6 else '2^400', 'damage', damage,
                  'retained, unconditional, detector calls given trigger',
                  *(f'{float(z):.13g}' for z in (p, p*left, c)), flush=True)
        for shift, goal in ((0, F(1, 2)), (1, F(95, 100)), (3, 1-F(1, 10**9))):
            k = 1 << (exponent+shift)
            old = audit(job, pre, damage, k//2)
            new = audit(job, pre, damage, k)
            assert old[1] < goal < new[0]
            print('first exponent', damage, float(goal), exponent+shift,
                  'bracket', float(old[1]), float(new[0]), flush=True)


def history():
    w = float(ref.COLD)
    for d in (0, 1, 3):
        final = entangled(d, w, 7)
        print('spectator', d, 'mass and coherence', final.trace().real, abs(final[0, 1]))
        # The two halves have exchanged overlaps for opposite spectators.
        tq = 1/((1+w)*(1+w**(d+1)))
        sq = w**(d+2)*tq
        c = sqrt(tq*sq)*(2-tq-sq)/(tq+sq-2*tq*sq)
        assert 0 < c*c < .001
        print('infinite cap cross multiplier', c*c)


if __name__ == '__main__':
    history()
    for dec0 in (False, True):
        clock(dec0)
