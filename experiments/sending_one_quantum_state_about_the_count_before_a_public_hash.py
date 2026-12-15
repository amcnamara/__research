"""A qubit retained through a reversible oracle call at transition counts.

Distributional scores, active calls and empty effects use rational arithmetic.
Direct state vectors and printed spectral diagnostics are numerical checks.
"""
from fractions import Fraction as F
from math import comb, isqrt
from functools import cache

import numpy as np

from searching_a_public_bucket_without_the_witness_count_under_both_clocks import (
    bucket_law, occupancy, physical,
)
from reading_a_forced_mask_by_searching_the_public_hash_bucket import (
    HashBody, parity, parse, public_rows, verify,
)
from undoing_a_slow_reader_on_the_forced_history_distribution import rows as signed


# Numerators over 5. Left, middle and right message states.
V = [(5, 0), (3, 4), (0, 5)]
P = [np.outer(v, v)/25 for v in V]
I = np.eye(2)
ROT = np.array([[4, -3], [3, 4]])/5


def cap(y):
    return isqrt(y-1)//4+1


def step(values, groups, y):
    signed_sum = sum((1-2*(i % 2))*v*m for i, (v, m) in enumerate(zip(values, groups)))
    return [2*signed_sum-(1-2*(i % 2))*v*y for i, v in enumerate(values)]


@cache
def compressed(i, state, left, right):
    # Data amplitudes are in units of 1/sqrt(Y). The four groups
    # are unmarked and marked on each side. The two work amplitudes
    # rotate conditionally before the oracle and undo after diffusion.
    y = 1 << (12-i)
    sizes = [y//2-left, left, y//2-right, right]
    a, b = state
    x = step([5*a]*2+[4*a-3*b]*2, sizes, y)
    z = step([5*b]*2+[3*a+4*b]*2, sizes, y)
    d = 25*y
    assert sum(k*(p*p+r*r) for p, r, k in zip(x, z, sizes)) == d*d*y
    u, v = V[i-4]
    out = [5*(u*x[j]+v*z[j]) if j < 2 else
           u*(4*x[j]+3*z[j])+v*(4*z[j]-3*x[j]) for j in range(4)]
    d *= 25
    kept = F(sum(k*p*p for k, p in zip(sizes, out)), d*d*y)
    for _ in range(cap(y)-2):
        out = step(out, sizes, y)
        d *= y
    assert F(sum(k*p*p for k, p in zip(sizes, out)), d*d*y) == kept
    success = F(left*out[1]**2+right*out[3]**2, d*d*y)
    assert 0 <= success <= kept <= 1
    calls = 1+(cap(y)-1)*kept
    return success, calls


def direct(i, state, left, right):
    y = 1 << (12-i)
    marks = np.zeros(y, dtype=bool)
    marks[:left] = marks[y//2:y//2+right] = True
    amp = np.tile(np.array(state)/(5*np.sqrt(y)), (y, 1))
    amp[y//2:] = amp[y//2:] @ ROT.T
    assert np.linalg.matrix_rank(amp) == 2
    amp[marks] *= -1
    amp = 2*amp.mean(axis=0)-amp
    amp[y//2:] = amp[y//2:] @ ROT
    out = amp @ (np.array(V[i-4])/5)
    kept = out @ out
    for _ in range(cap(y)-2):
        out[marks] *= -1
        out = 2*out.mean()-out
    return out[marks] @ out[marks], 1+(cap(y)-1)*kept


def compare():
    trials = 0
    for i in range(4, 7):
        for state in V:
            for x in range(9):
                for a in range(x+1):
                    exact = list(map(float, compressed(i, state, a, x-a)))
                    check = direct(i, state, a, x-a)
                    assert np.max(np.abs(np.array(exact)-check)) < 1.e-12
                    trials += 1
    print("entangled comparisons", trials)


def averaged():
    # q=16, n=14, R=12, T=2. Symmetry of the uniform hidden set.
    for j, state in enumerate(V, 1):
        m = 1 << j
        force = joint = total = paid = success = 0
        for _, y, mass in bucket_law(16, 12):
            i = 13-y.bit_length()
            for x, prob, f in occupancy(12, y, m):
                w = mass*prob
                force += w*f
                if not y or i not in (4, 5, 6):
                    continue
                for a in range(x+1):
                    p = w*F(comb(y//2, a)*comb(y//2, x-a), comb(y, x))/2
                    s, c = compressed(i, state, a, x-a)
                    joint += p*f*s
                    paid += p*f*c
                    total += p*c
                    success += p*s
        assert 0 < joint <= success and paid <= 2*force and total <= 2
        print(f"M={m} force={float(force):.9f} hit|F={float(joint/force):.9f} "
              f"raw hit={float(success):.9f} forced calls={float(paid/force):.9f} "
              f"raw calls={float(total):.9f}")


def sequential(states, effects):
    # The positive square root is one possible instrument here.
    # The theorem also works by undoing a coherent reach test.
    k = len(states)
    eye = np.eye(len(states[0]))
    assert len(effects) == k
    keep = eye
    cumulative = np.zeros_like(eye)
    powers, returns = [], []
    for j, (rho, e) in enumerate(zip(states, effects)):
        ev, vectors = np.linalg.eigh(eye-e)
        assert ev.min() > -1.e-9 and ev.max() < 1+1.e-9
        passed = keep.T @ e @ keep
        cumulative += passed
        powers.append(np.trace(rho @ e))
        returns.append(np.trace(rho @ passed))
        earlier = sum(np.sqrt(max(0, np.trace(f @ rho))) for f in effects[:j])
        assert np.sqrt(max(0, returns[-1])) + earlier >= np.sqrt(powers[-1])-1.e-10
        keep = ((vectors*np.sqrt(np.maximum(0, ev))) @ vectors.T) @ keep
    assert np.linalg.norm(cumulative+keep.T @ keep-eye) < 1.e-9
    assert sum(returns) <= len(eye)+1.e-9
    return np.array(powers), np.array(returns)


def effects():
    out = []
    for i in range(4, 7):
        l = cap(1 << (12-i))
        test = (9*I+7*P[i-4])/25
        e = (I+(l-1)*test)/(2*l)
        for v in V:
            c = compressed(i, v, 0, 0)[1]
            assert abs(float(c/(2*l))-np.array(v) @ e @ np.array(v)/25) < 1.e-12
        out.append(e)
    for family in (P, out):
        comm = np.linalg.norm(family[0] @ family[1]-family[1] @ family[0])
        assert comm > .001
        print(f"commutator {comm:.6g}, fresh and sequential", *sequential(P, family))
    # An independent test of many spaced effects on mixed inputs.
    for spacing in (6, 12):
        k = 25
        basis = np.eye(k)
        basis[1:, 0] = 2.**(-np.arange(1, k)*spacing/2)
        basis /= np.linalg.norm(basis, axis=1)[:, None]
        projectors = [np.outer(v, v) for v in basis]
        states = [.75*p+.25*np.diag(np.eye(k)[-1]) for p in projectors]
        for j, state in enumerate(states):
            for a, prior in enumerate(projectors[:j]):
                assert np.trace(prior @ state) <= 2.**(-(j-a)*spacing)+1.e-14
        power, ret = sequential(states, projectors)
        assert min(ret) >= min(power)/4
        print(f"mixed {k=} {spacing=} min fresh={min(power):.8f} min decoded={min(ret):.8f}")


def numbered():
    # Same parameters as the hidden-set calculation. The public table
    # now determines the count, the low addresses and the dead case.
    blank = HashBody(14, ())
    pins = [(-j, a, b) for j in range(4, 15) for a in (1, -1) for b in (2, -2)]
    hits = dead = 0
    for j, state in enumerate(V, 1):
        m, i = 1 << j, j+3
        p = HashBody(14, tuple(signed(range(m))+pins))
        for flip, z in ((0, 0), (0, 1), (1, 0)):
            rows = tuple((1 << a)+flip*(a == 4) for a in range(4, i+4))
            history = p.history(i, 4, rows+(0,)*(p.q-1-i), 1, z)
            arms = public_rows(p, None, history)
            groups, tests, raw, h = parse(blank, arms)
            assert raw == history and h == 1 and tests == rows
            assert all(groups.pop((1, 2, a)) == set(range(4)) for a in range(4, 15))
            words = sorted(groups.pop((1, 2, 3), set(range(8))))
            assert not groups and words == list(range(m))
            live = [x for x in words if not any(parity(t & (2*x+1)) for t in tests)]
            success, calls = compressed(i, state, len(live), 0)
            if not live:
                assert flip and success == 0 and calls >= 1
                dead += 1
                continue
            # All live points are on the same side of the highest free
            # bit and have equal amplitude. Check a representative.
            x = live[0]
            b = z ^ parity(h & blank.field.tag(x, blank.t))
            out = blank.complete(history, b, [x])
            assert verify(p, history, b, arms[b], out)
            assert not verify(p, history, 1-b, arms[1-b], out)
            hits += 1
            assert success > 0 and calls/2 <= 2
        s, c = compressed(i, state, m, 0)
        print(f"named {p.n=} M={m} active={len(p.base)} "
              f"hit={float(s/2):.8f} calls={float(c/2):.8f}")
    print(f"named {hits=} {dead=}")


if __name__ == "__main__":
    compare()
    averaged()
    effects()
    physical()
    numbered()
