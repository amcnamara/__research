"""Coherent cost comparison for the measured conditional walk.
Each input column is tested including all controls and the common phase.
"""
from math import ceil, pi, sin, sqrt

import numpy as np
from check_full_rejection_costs_after_a_cold_walk_leaf import tester, ref


def coherent_move(columns, start, target, q, rounds):
    # Layout: rotation coin then system, conditioned on a stored outside label.
    one = np.array([0., 1.])
    s = sin(pi/(4*rounds+2))/sqrt(q)
    source = np.array([sqrt(1-s*s), s])
    eye = np.eye(2*len(start))
    goal = np.kron(np.outer(one, one), target)
    init = np.kron(np.outer(source, source), start)
    step = (2*init-eye)@(eye-2*goal)
    data = np.kron(source[:, None], columns)
    out = np.linalg.matrix_power(step, rounds)@data
    # A final X on the coin returns its active branch to zero.
    a, b = np.split(out, 2)
    return b, np.linalg.norm(a)


def query(state, probe, mask):
    # Apply H, controlled cube, and H to the requested controller bit.
    result = np.empty_like(state)
    for word in range(len(state)):
        if word & mask:
            continue
        x, y = state[word], state[word ^ mask]
        plus = (x+y)/sqrt(2)
        minus = (np.eye(len(probe))-2*probe)@((x-y)/sqrt(2))
        result[word] = (plus+minus)/sqrt(2)
        result[word ^ mask] = (plus-minus)/sqrt(2)
    return result


def comparison(damaged, bridge):
    # Energy of one parity row involving the leaf and further data rows.
    w = float(ref.COLD)
    E = [(s ^ x ^ y)+damaged*(s ^ x) for s in range(2) for x in range(2) for y in range(2)]
    bit = tester(E, 1, lambda r: r & 2, w)
    spec = tester(E, 1, lambda r: r & 4, w)
    ray = [tester(E, 1, lambda r: r//2 % 2 == b, w) for b in (0, 1)]
    change = tester(E, 2, lambda r: r % 2 == bridge, w)
    f = np.zeros((8, 4))
    for x in range(4):
        # Positive coordinate on leaf 0 sets the phase on each ray.
        delta = E[2*x+1]-E[2*x]
        f[2*x:2*x+2, x] = np.array([w**(delta/2), -1])/sqrt(1+w**delta)
    # For each controller label compute the actual squared overlap from rows only.

    def prob(label):
        here = 2*label+bridge
        leaf = w**E[here ^ 1]/(w**E[here]+w**E[here ^ 1])
        data = w**E[here ^ 2]/(w**E[here]+w**E[here ^ 2])
        return leaf*data
    rounds = ceil(1/sqrt(min(map(prob, range(4)))))
    state = np.zeros((4, 8, 4))
    state[0] = f
    saved = query(query(state, bit, 1), spec, 2)
    leakage = 0.
    for label, block in enumerate(saved):
        old = ray[label & 1]
        new = ray[1-(label & 1)]
        current, a = coherent_move(block, old, change, prob(label), rounds)
        saved[label], b = coherent_move(current, change, new, prob(label ^ 1), rounds)
        leakage += a+b
    # Both incidences of the bridge have opposite signs. Correct this
    # phase even for a branch under external control, then erase the copy.
    erased = query(query(-saved[[1, 0, 3, 2]], bit, 1), spec, 2)
    ideal = np.zeros_like(erased)
    ideal[0] = f[:, [1, 0, 3, 2]]
    err = np.linalg.norm(erased-ideal)+leakage
    assert err < 2e-8
    print('field, bridge, iterations, error', damaged, bridge, rounds, err)


def cap_for_print(flipped):
    # Minimize the squared overlap over both ordinary and omitted changes.
    # Reversing a change also covers the second leg of the bridge.
    from math import isqrt
    from itertools import product

    def mass(a, b):
        return ref.COLD**(flipped+a*(63-2*flipped)+b)
    Q = []
    for a, b, h in product(range(2), repeat=3):
        u = mass(a, b)
        v = mass(1-a, b ^ h)
        Q.append(ref.COLD**(1-b)*v/((1+ref.COLD)*(u+v)))
    q = min(Q)
    assert q == ref.COLD**(65-2*flipped)/((1+ref.COLD)*(1+ref.COLD**(64-2*flipped)))
    rounds = 1+isqrt(q.denominator//q.numerator)
    assert rounds**2*q >= 1
    assert (rounds-1)**2*q < 1
    print("printed flips, rounds for either leg", flipped, rounds)


if __name__ == '__main__':
    for width in (0, 1, 3):
        for leaf in (0, 1):
            comparison(width, leaf)
    cap_for_print(0)
    cap_for_print(31)
