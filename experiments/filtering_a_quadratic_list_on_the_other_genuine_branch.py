"""Changing eigensigns on the hard branch of a reduced genuine print.

Integer amplitudes through two measurements, including all outcomes.
The signed six-edge measure has positive marginals on the two used bits.
It is deliberately too small for asymptotic positivity on larger lists.
"""
from fractions import Fraction as Q
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from averaging_a_planted_address_over_all_the_old_words import (
    N, PIN, SWITCH, admissible, bit, folded, project, signed_pair,
    signs, source, table, tap)


def old():
    stars, rows = source()
    for j in range(N, N+6):
        mask = SWITCH | (1 << j) | 1
        rows.extend((mask, (1 << j) | a) for a in (0, 1))
    assert [w for w in range(1 << (N+6))
            if all(w & d != a for d, a in rows)] == [0]
    weights = []
    for e in range(64):
        w = e | ((1 - (e & 1)) << 6) | PIN | SWITCH
        weights.append(1 + sum(signs(w & s) for s in stars[:-1]))
    assert min(weights) == -1
    assert [sum(weights[j::4]) for j in range(4)] == [16]*4
    # Five genuine affine totals. Each proposed address has two free
    # completions in the six extra bits for every fixed active edge word.
    rng = Random(17923)
    while True:
        parts = [[rng.getrandbits(N+7) for _ in range(5)] for _ in range(5)]
        aggregate = folded(parts)
        if len(set(x >> (N+1) for x in table(aggregate))) == 32:
            break
    for e in range(64):
        w = e | ((1 - (e & 1)) << 6) | PIN | SWITCH
        totals = [project(aggregate, ((w | (c << N)) << 1) | 1)
                  for c in range(64)]
        assert all(totals.count(j) == 2 for j in range(32))
    live = project(aggregate, 1)
    assert signs((live ^ aggregate[0]) & 1) == 1
    assert sum(signs((j ^ aggregate[0]) & 1) for j in range(32)) == 0
    print("old names, clauses, actual, projected multiplicity", N+6, len(rows), live, 2)
    return rows, parts, live, weights


def cutoff(s, d):
    # T_d((s+1-2x)/(s-1)) with common denominator (s-1)^d removed
    p, q = [1], [s+1, -2]
    for _ in range(1, d):
        z = [0]*(len(q)+1)
        for i, v in enumerate(q):
            z[i] += 2*(s+1)*v
            z[i+1] -= 4*v
        for i, v in enumerate(p):
            z[i] -= (s-1)**2*v
        p, q = q, z

    def integral(a):
        return sum(Q(x*y*a**(i+j+1), i+j+1)
                   for i, x in enumerate(q) for j, y in enumerate(q))
    h = [1-integral(i)/integral(s) for i in range(s+1)]
    assert h[0] == 1 and h[-1] == 0 and h[1] < Q(1, 100)
    assert all(h[i] > h[i+1] for i in range(s))
    for b in range(s+1):
        for m in range(s+1-b):
            drop = h[b]**2-h[b+m]**2
            assert 0 <= drop <= m
            if m:
                assert h[b+m]**2 <= h[1]**2
    return h


CHAR = np.array([[signs(i & j) for i in range(64)] for j in range(64)])
PAIR = np.array([signs((c & (c >> 2)) & 3) for c in range(64)])
LAST = np.array([signs((c & (c >> 1)) & 16) for c in range(64)])
QFULL = PAIR*LAST
C = np.arange(64)


def measure(v, generators, direction):
    # First strip the common quadratic, apply each signed shift, then
    # restore. Return 4 times each projected vector to keep integers.
    out = [v*direction]
    for g in generators:
        out = [w+s*w[..., C ^ g] for s in (1, -1) for w in out]
    result = np.array(out)*direction
    assert np.array_equal(sum(result), 4*v)
    assert (result*result).sum() == 16*(v*v).sum()
    return result


def tag(label, generators):
    return sum(bit(g & label) << j for j, g in enumerate(generators))


def test(weights):
    # The labels are affine in the latent bits, not constants.
    # The third parent has a compact restriction, pinned at c_4=0.
    h = cutoff(7, 9)
    w1, w2 = (1, 2), (16, 32)
    beta = np.array([2, -1, -1, 1, -2, 1, 3])
    seen, norm, loss, bad, collapse = set(), Q(0), Q(0), 0, 0
    for e in range(4):
        a = [0, e, (e >> 1) ^ ((e & 1) << 1)]
        b = [x << 4 for x in (e, 0, 3 ^ e)]
        u = np.stack([*CHAR[a], *(QFULL*CHAR[b]), PAIR*((C & 16) == 0)])
        # Every pair of the six rays in opposite groups has trace overlap
        # 1/64. With the undeformed third phase it can vanish instead.
        for x in a:
            for y in b:
                for f in (QFULL, PAIR):
                    z = f*CHAR[y]
                    pa = np.outer(CHAR[x], CHAR[x])
                    pb = np.outer(z, z)
                    m = pa @ pb @ pa
                    power = int(z @ CHAR[x])**2 if f is QFULL else 256
                    assert np.array_equal(m @ m, 64*power*m)
                    if f is QFULL:
                        assert power == 64
                    else:
                        assert (z @ CHAR[x])**2 in (0, 256)
                        seen.add(bool(m.any()))
        # Exact average of all length-two tests including zero vectors,
        # repetitions and linearly dependent choices. Transform directly
        # to the coin Fourier basis, then sum all squared coefficients
        # whose pair of shifted readings agrees with the candidate.
        for label in a:
            energy = (CHAR @ QFULL)**2
            equal = CHAR[np.arange(64) ^ label] == 1
            match = equal.astype(int) @ np.diag(energy) @ equal.T.astype(int)
            total = int(match.sum())
            assert total == 64**2*(64**2 + 3*int(energy[label]))//4
        move = measure(u, w1, np.ones(64, dtype=int))
        for j, out in enumerate(move):
            ma = sum(tag(x, w1) == j for x in a)
            assert all(bool(v.any()) == (j == tag(x, w1))
                       for v, x in zip(out[:3], a, strict=True))
            if not ma and any(row.any() for row in out[3:]):
                collapse += 1
            if j and any(row.any() for row in out[:3]):
                bad += 1  # fixed-label shortcut using the e=0 signs
            late = measure(out[3:], w2, LAST)
            for i, fin in enumerate(late):
                mb = sum(tag(x, w2) == i for x in b)
                assert all(bool(v.any()) == (i == tag(x, w2))
                           for v, x in zip(fin[:3], b, strict=True))
                weight = Q(sum(weights[e::4]), 64*64*16**2)
                full = beta[3:] @ fin
                rest = beta[-1]*fin[-1]
                norm += weight*h[ma+mb]**2*int(rest @ rest)
                loss += weight*h[ma+mb]**2*int((full-rest) @ (full-rest))
                assert ma+mb <= 6
    assert seen == {False, True} and collapse and bad
    assert loss <= 16*h[1]**2 and norm > 0
    # The true signed measure is not a global probability.
    # An all-bit singleton exposes a negative square.
    print("affine labels, histories, wrong fixed tags, no first hit",
          4, 64, bad, collapse)
    print("cutoff at 1, retained, removed, negative singleton",
          h[1], float(norm), float(loss), Q(min(weights), 64))


if __name__ == "__main__":
    clauses, layout, target, law = old()
    test(law)
    if "--print" in argv:
        with patch.object(tap, "generator", admissible):
            signed_pair(clauses, N+6, 0, layout, target)
