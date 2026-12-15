"""Read a NON-violation using only projections onto printed violations.

Small matrices check the relative reconstruction, the clock corner,
the polar compression and the inverse. The high-dimensional examples
use exact integer arithmetic on the free shifts and no Hilbert space array.
"""
from itertools import combinations
from math import log, tanh
from random import Random

import numpy as np

from copying_oblique_labels_of_public_clause_violations import (
    Gates, inverse_test, sweep, violated)
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from returning_from_the_neighbors_of_a_public_cubic_solution import dual, mv, tilted
from rotating_the_public_clauses_before_a_forced_reply import clause


def row(triple, R):
    a, b, c = triple
    return R[a] ^ R[b] ^ R[c]


def kernel_mass(columns, pivot, numerator, denominator):
    """Subtract 0 and one silent unit before division, with no round-off."""
    assert columns[pivot] == 0
    t = {0: 1}
    for u in columns:
        nxt = {}
        for x, v in t.items():
            nxt[x] = nxt.get(x, 0) + denominator*v
            nxt[x ^ u] = nxt.get(x ^ u, 0) + numerator*v
        t = nxt
    d = len(columns)
    return t[0]-(denominator+numerator)*denominator**(d-1), denominator**d


def from_chart(R, plant):
    # The first five physical rows compare successive free coordinates.
    # The sixth reads the first coordinate. No added private variables.
    tests = [tuple(sorted([(i+j) % 5 for i in (1, 2, 3)])) for j in range(5)]
    readings = [(0, 1, 3), (0, 2, 3), (0, 2, 4), (1, 2, 4), (1, 3, 5)]
    assert len(set(tests+readings)) == 10
    assert [row(t, R) for t in readings] == [29, 23, 30, 27, 31]
    groups = {}
    for triple in tests+readings:
        mask = sum(1 << i for i in triple)
        groups[triple] = [clause(triple, b) for b in range(64)
                          if not b & ~mask and parity((plant ^ b) & mask)]
    return tests, readings, groups


def span(D, yy):
    z, _ = np.linalg.qr(D[:, yy])
    return z@z.T


def opnorm(M):
    return np.linalg.norm(M, 2)


def read_nonviolations(d, R, chart, tests, readings, groups, D, t):
    """For each residual read all positions with value zero by shifting.
    Testers know the signed source, not its solution. True sets of free words
    are retained separately for checking the physical operators.
    """
    groups_flat = {c: a for a, clauses in groups.items() for c in clauses}
    access = Gates(D, chart, {i: c for i, c in enumerate(groups_flat)})
    actual = {c: (access.eye-A)/2 for c, A in access.ref.items()}
    check = {c: {i for i, x in enumerate(chart) if violated(c, x)} for c in actual}
    clauses = {a: access.support(actual[c] for c in cs) for a, cs in groups.items()}
    impaired, correct = [], []
    anchors = []
    for j, a in enumerate(tests):
        columns = [mv([R[i] for i in a], 1 << p) for p in range(d)]
        p, q = kernel_mass(columns, j, 1, 10)
        assert 10**d*p//q == 11  # 0.1^4 + 0.1^5
        ker = [v for v in range(1 << d) if mv([R[i] for i in a], v) == 0]
        assert ker == sorted([0, 1 << j, 31 ^ (1 << j), 31])
        pieces = []
        for marks in groups[a]:
            T = actual[marks]
            for c, ix in groups_flat.items():
                if not any(R[i] >> j & 1 for i in ix):
                    continue
                S = access.meet([T, actual[c]])
                ys = check[marks] & check[c]
                assert opnorm(S-span(D, sorted(ys))) < 1.e-10
                if np.trace(S) > .5:
                    assert all((y ^ (1 << j)) not in ys for y in ys)
                    pieces.append((S, T, ys))
        anchors.append(pieces)
    worst, no_sub, clocks, folders = 0., 0., [], []
    for ix in readings:
        total = np.zeros_like(D)
        accumulated = np.zeros_like(D)
        found = set()
        count = 0
        for j, pieces in enumerate(anchors):
            if not row(ix, R) >> j & 1:
                continue
            bad = clauses[ix]
            failures = set.union(*(check[c] for c in groups[ix]))
            for S, T, ys in pieces:
                direct = access.meet([S, bad])
                cross = S@access.meet([T, bad])@S
                recovered = (cross-direct)/(t*t)
                assert all(((y ^ (1 << j)) in failures) != (y in failures) for y in ys)
                ideal = span(D, sorted(ys-failures))
                worst = max(worst, opnorm(recovered-ideal))
                no_sub = max(no_sub, opnorm(cross/t**2-ideal))
                found.update(ys)
                accumulated += recovered
                total += S
                count += 1
        clocks.append(count)
        A = accumulated@np.linalg.pinv(total, rcond=1.e-10, hermitian=True)
        F = access.support([total])
        assert opnorm(F-span(D, sorted(found))) < 1.e-10
        folders.append(F)
        impaired.append(F-A)
        correct.append(failures)
    W = access.meet(folders)
    chosen = [j for j in range(1 << d) if opnorm(W@D[:, [j]]-D[:, [j]]) < 1.e-8]
    assert abs(np.trace(W)-len(chosen)) < 1.e-8
    J = D[:, chosen]
    oracle = [J@np.diag([int(y in fail) for y in chosen])@np.linalg.pinv(J)
              for fail in correct]
    physical = [W@A@W for A in impaired]
    error = max(opnorm(a-b) for a, b in zip(oracle, physical))
    # If there is no marker a shifted and an unshifted word can coexist.
    # At least one such pair is checked through its literal T and violation.
    _, T, _ = anchors[0][0]
    bad = clauses[readings[0]]
    assert opnorm((T@access.meet([T, bad])@T-access.meet([T, bad]))/t**2) < 1.e-8
    assert np.trace(T-access.meet([T, bad])) > 1.99
    return W, chosen, oracle, physical, (worst, no_sub, error, clocks)


def evolve(d, W, bits, L, t):
    """Block (last,first) via forward substitution. Polar at whole clock only."""
    size = 1 << d
    V = np.zeros((size, size, size))
    V[0] = W
    for i, bit in enumerate(bits):
        move = mv(L, 1 << i)
        V += bit@(V[np.arange(size)^move]-V)
    a, weights, b = np.linalg.svd(V.reshape(-1, size), full_matrices=False)
    valid = weights > 1.e-9
    assert np.count_nonzero(valid) == round(np.trace(W))
    U = (a[:, valid]@b[valid]).reshape(size, size, size)
    cumulative = np.eye(size)
    for pairs, theta in sweep(d):
        K = np.zeros_like(cumulative)
        for x, y in pairs:
            K += U[x].T@U[y]-U[y].T@U[x]
        eig, base = np.linalg.eigh(1j*K)
        step = (base*np.exp(1j*theta*eig/t))@base.conj().T
        assert abs(step.imag).max() < 1.e-10
        cumulative = step.real@cumulative
    assert opnorm(cumulative.T@cumulative-np.eye(size)) < 1.e-9
    return cumulative


def small(plant, R, dead=False):
    d = 5
    offset = int(dead)
    chart = [mv(R, y) ^ offset for y in range(32)]
    tests, readings, groups = from_chart(R, mv(R, plant))
    body = HashBody(6, [c for cs in groups.values() for c in cs])
    solutions = [x for x in range(64) if body.verified(x)]
    assert solutions == [mv(R, plant)]
    h = (31 << 1) | offset
    L = dual([row(i, R) for i in readings], d)
    print("layout", body.n, "slots", len(body.base), "solution", solutions, "dead", dead)
    for beta in [log(6)/6, .1, .02]:
        D = tilted(d, -beta)
        t = tanh(beta)
        W, chosen, oracle, physical, info = read_nonviolations(
            d, R, chart, tests, readings, groups, D, t)
        worst, wrong, error, counts = info
        if not dead:
            assert all((plant ^ (1 << i)) in chosen for i in range(d))
        A, B = (evolve(d, W, bits, L, t) for bits in [physical, oracle])
        hit = inverse_test(body, [h], chart, A)
        assert (hit == 0.) == dead
        if not dead:
            assert np.linalg.norm(A@tilted(d, beta)[:, plant]-tilted(d, beta)[:, plant]) < 1.e-9
        print(" charts", counts, "W", len(chosen), "slope %.7g" % beta,
              "tail %.7g unshifted %.7g local %.7g read %.7g circuit %.7g hit %.9g" %
              (t**4+t**5, wrong, worst, error, opnorm(A-B), hit))


def large():
    """Test the exact sparse kernel certificate on a larger random basis."""
    d = 240
    rng = Random(8852991)
    while True:
        R = [rng.getrandbits(d) for _ in range(d)]
        pivots = {}
        for v in R:
            while v:
                p = v.bit_length()
                if p not in pivots:
                    pivots[p] = v
                    break
                v ^= pivots[p]
        if len(pivots) == d:
            break
    pool = [R[j:j+3] for j in range(3, d-2, 3)]
    # Plant zero and forbid 111 on each disjoint triple.
    targets = [mv(R[:3], 1 << j) for j in range(d)]
    count, candidates = 0, []
    for test in range(d):
        z = 1 << test
        ok = set()
        for j in range(d):
            if not targets[j] or targets[j] in ok:
                continue
            changed = [mv(T, 1 << j) for T in pool]
            stationary = [i for i, a in enumerate(changed) if not a]
            witnesses = [i for i in stationary if mv(pool[i], z) == 7]
            if j == test:
                assert not witnesses
            if len(witnesses) >= 2 and any(a and mv(T, z) == 7 for a, T in zip(changed, pool)):
                ok.add(targets[j])
                if len(candidates) < 3:
                    candidates.append((test, j, witnesses))
        count += len(ok) == 7
    print("240 free units covered with two hits and one marker", count)
    assert count > 190
    for test, j, witnesses in candidates:
        for r in range(1, min(len(witnesses), 4)+1):
            partial = [u for i in witnesses[:r] for u in pool[i]]
            cols = [mv(partial, 1 << k) for k in range(d)]
            numerator, denominator = kernel_mass(cols, j, d.bit_length(), d)
            # Sum characters of each dual check, independently of the DP.
            weights = [sum(parity(m & a) for a in cols) for m in range(1 << len(partial))]
            v = sum((d+8)**(d-w)*(d-8)**w for w in weights)
            assert v == (numerator+denominator+8*d**(d-1)) << len(partial)
            print("unit", test, "shift", j, "triples", r,
                  "tail %.8g" % (numerator/denominator))
    # Actual proof constants. Binomial(12l,l) <= (12^12/11^11)^l < 32^l.
    assert 12**12 < 32*11**11


if __name__ == "__main__":
    for dead in (False, True):
        small(13, [3, 6, 12, 24, 17, 1], dead)
    large()
