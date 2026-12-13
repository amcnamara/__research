"""Full disclosed-file errors, private memory bounds and the adjacent-layer polar map."""

from fractions import Fraction as Q
from math import asin, comb, cos, pi, sin, sqrt

import numpy as np

from approximate_prism_interfaces_against_disclosure import (
    arm, chain_coordinates, classical_cut, marked_laws, middle, ordinary,
    provisional, shared_vacuum, trace_error, two_bases, uniform_layers,
)


def random_plan(rng, width, calls):
    lanes = width+3
    state = rng.normal(size=lanes)+1j*rng.normal(size=lanes)
    queries = []
    for _ in range(calls):
        mix, _ = np.linalg.qr(rng.normal(size=(lanes, lanes))+1j*rng.normal(size=(lanes, lanes)))
        addresses = rng.permutation(np.array(list(range(width))+[width, width, 0]))
        queries.append((mix, addresses))
    return state/np.linalg.norm(state), queries


def first_condition(b, t):
    """On the known arm rotate toward a uniform mark. Grover's final mixer is immaterial."""
    start = np.ones(b)/sqrt(b)
    grover = 2*np.outer(start, start)-np.eye(b)
    return start, [(grover, np.arange(b))]*t


def signal_lower(b, t, eps):
    angle = 2*t*asin(1/sqrt(b))
    s, c = sin(angle), cos(angle)
    return (max(0.0, s*c-eps)**2*(1-1/b)/eps-eps)*b


def grover_controls():
    for b in (2, 3, 5, 8, 16, 32, 64):
        for t in (1, 2):
            start, table = first_condition(b, t)
            ideal, blank = marked_laws(start, table, b)
            joint = shared_vacuum(start, table, b)
            costs = [trace_error(ideal[h], joint[h]) for h in (0, 1)]
            mixed = two_bases(start, table, b)
            assert trace_error(joint[0], mixed[0]) < 1e-10
            assert trace_error(joint[1], mixed[1]) < 1e-10
            a = 2*t*asin(1/sqrt(b))
            assert abs(trace_error(ideal[0], blank[0])-abs(sin(a))) < 1e-10
            assert abs(costs[0]) < 1e-10 and abs(costs[1]-sin(a)**2) < 1e-10
            assert max(costs) <= 4*t*t/b+1e-10
            if 2*t*asin(1/sqrt(b)) < pi/4:
                eps = max(costs)
                assert sin(a)*cos(a) <= eps+sqrt(eps*(1-eps))+1e-10
    for r in (6, 10, 15, 20):
        b, t = 1 << (3*r), 1 << r
        a = 2*t*asin(1/sqrt(b))
        gap = sin(a)*cos(a)
        lo = (2*gap/(1+sqrt(1+4*gap)))**2
        hi = 4*t*t/b
        assert lo <= sin(a)**2 <= hi
        m = signal_lower(b, t, hi)
        assert 0 < m <= 2*b-1
        print("One-mark log2 half size, t, blank, lower/upper whole errors, m/b lower",
              3*r, t, sin(a), lo, hi, m/b, flush=True)


def mixed_controls():
    rng = np.random.default_rng(3447)
    tested = 0
    for b in (2, 3, 4, 8, 13):
        frame = arm(b)
        assert np.max(abs(frame.T@frame-np.eye(b))) < 1e-12
        for i in range(b):
            f = frame[:, i]
            g = f.copy()
            g[0] = 0
            g /= np.linalg.norm(g)
            ref = np.eye(b)-2*np.outer(f, f)
            null = np.eye(b)-2*np.outer(g, g)
            enhanced = ref@null@ref
            assert abs(np.linalg.norm(enhanced-ref, 2)-2/sqrt(b)) < 1e-11
            assert abs(np.linalg.norm(enhanced-2*ref+null, 2)-4/b) < 1e-11
        for t in range(4):
            for _ in range(4):
                start, table = random_plan(rng, 2*b, t)
                ideal, blank = marked_laws(start, table, b)
                for simulate, bound in ((provisional, 4), (shared_vacuum, 4),
                                        (two_bases, 4), (classical_cut, 12)):
                    full = simulate(start, table, b)
                    for h in (0, 1):
                        assert trace_error(ideal[h], blank[h]) <= 2*t/sqrt(b)+1e-10
                        assert trace_error(ideal[h], full[h]) <= bound*t*t/b+1e-10
                        tested += 1
    print("Full tag-plus-caller random comparisons", tested, flush=True)


def controlled_powers(n, t, layers):
    # Compare G^t and G^(1-t) by retaining the branch qubit.
    uniform = np.ones(n)/sqrt(n)
    g = 2*np.outer(uniform, uniform)-np.eye(n)
    identity = np.eye(n)
    block = np.zeros((2*n, 2*n))
    block[:n, :n], block[n:, n:] = g, g
    queries = []
    for r in range(t):
        mix = block.copy()
        if r == 0:
            mix[:n, :n] = identity
        if r == t-1:
            mix[n:, n:] = identity
        queries.append((mix, np.concatenate((np.arange(n), np.arange(n) if r < t-1 else np.full(n, n)))))
    start = np.tile(uniform, 2)/sqrt(2)
    responses = []
    for layer in layers:
        state = ordinary(start, queries, layer)
        a, b = state[:, :n]@g, state[:, n:]
        observed = np.sum(abs(a+b)**2, axis=1)/2
        assert np.ptp(observed) < 1e-11
        responses.append(observed.mean())
    gap = abs(responses[0]-responses[1])
    assert abs(gap-abs(sin((2*t-1)*asin(1/n)))) < 1e-10
    return start, queries, gap


def balanced():
    rng = np.random.default_rng(592)
    comparisons = commutators = 0
    for n in (3, 5, 7, 9):
        k = n//2
        layers = uniform_layers(n)
        up = np.array([[float((s & y) == s) for s in layers[0]] for y in layers[1]])
        l, _, r = np.linalg.svd(up)
        polar = l@r
        low, high = chain_coordinates(n, layers, k)
        assert np.max(abs(high@low.T-polar)) < 1e-11
        for t in range(1, k+1):
            cl, ch = coordinates = chain_coordinates(n, layers, t)
            assert np.max(abs(polar@cl-ch)) < 1e-10
            before, _ = chain_coordinates(n, layers, t-1)
            for i in range(n):
                a, b = (np.array([(-1)**((w >> i) & 1) for w in layer]) for layer in layers)
                commutator = polar*a[None, :]-b[:, None]*polar
                assert abs(np.linalg.norm(commutator@before, 2)-2/(n-2*t+2)) < 1e-10
                commutators += 1
            masks = [s for s in range(1 << n) if s.bit_count() == t]
            rdim = comb(n, t)-comb(n, t-1)
            for h in (0, 1):
                weight = k+h
                v = np.array([[(-1)**((s&w).bit_count()) for w in layers[h]] for s in masks])
                eig = np.linalg.eigvalsh(v@v.T/v.size)
                factor = Q((4**t)*comb(n-2*t, weight-t), comb(n, weight))
                assert sum(abs(eig-float(factor)/len(masks)) < 1e-12) >= rdim
                assert factor >= 1 and rdim*factor <= len(masks)
            start, table, gap = controlled_powers(n, t, layers)
            plans = [(start, table)]+[random_plan(rng, n, t) for _ in range(6)]
            for trial, (start, table) in enumerate(plans):
                err = [trace_error(ref, sim) for ref, sim in middle(start, table, layers, coordinates)]
                assert max(err) <= t/(n-2*t+2)+1e-10
                if not trial:
                    assert max(err) >= gap/2-1e-10
                comparisons += 2
    print("Central-layer commutator norms and disclosed comparisons", commutators, comparisons, flush=True)
    for r in (3, 6, 10):
        n, t = 2**(3*r)+1, 2**r
        low = sin((2*t-1)*asin(1/n))/2
        high = t/(n-2*t+2)
        rank_ratio = 1-t/(n-t+1)
        alpha = sqrt(high)
        retained = rank_ratio*(rank_ratio*(1-high/alpha)**2-high)/(1+alpha)
        assert 0 < low < high and 0 < retained < 1
        print("Center size, t, lower/upper error and conservative dimension fraction", n, t, low, high, retained)


if __name__ == "__main__":
    mixed_controls()
    grover_controls()
    balanced()
