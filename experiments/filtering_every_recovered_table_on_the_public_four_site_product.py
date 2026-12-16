"""Three checks on the normalized deletion equations.

The only nonstandard dependencies are those of the recovered graph parser,
including NumPy and NetworkX. The numerical eigendecompositions use small
instances or the sector invariant under all permutations of the true bits.
They are diagnostics only. The incidence and rank tests use exact arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, sqrt
from random import Random

import numpy as np

from recovering_the_public_checks_inside_a_scrambled_switch_graph import (
    Reader, dense, parity, public_graph, solve, tables, values,
)


def check_micro():
    """All vertices, equations and work on one actual six-table example."""
    tabs = tables(3, [(1, 2, 3)], (2, 4))
    g, _ = public_graph(tabs, Random(77))
    reader = Reader(g)
    t = reader.tables
    K = len(t)
    # states are (subset of tables, occupied vertices)
    states = [(0, frozenset())]
    for j, a in enumerate(t):
        states += [(s | (1 << j), p | {v}) for s, p in states for v in a
                   if not g[v].keys() & p]
    chart = {s: h for h, s in enumerate(states)}
    top, = [i for i, (s, p) in enumerate(states) if s.bit_count() == K]
    assert len(chart) == len(states) == 187 and len(t) == 6
    hrows = []
    signed, plain = [], []
    transfer = np.zeros(len(states))
    transfer[0] = 1
    transfer[top] = -1
    # For the second dual, keep true parents and annihilate each false child
    # by expanding the remaining tables in cyclic order.
    true = states[top][1]
    where = {}
    for i, (s, p) in enumerate(states):
        k = len(p)
        for j, tab in enumerate(t):
            if s >> j & 1:
                continue
            row = np.zeros_like(transfer)
            row[i] = 1
            for v in tab:
                child = s | (1 << j), p | {v}
                if child in chart:
                    row[chart[child]] = -sqrt((K-k)/(k+1))
            where[i, j] = len(hrows)
            hrows.append(row)
            plain.append(1/(sqrt(comb(K, k))*(K-k)))
            signed.append(plain[-1] if p <= true else 0.)
    B = np.array(hrows)
    for (i, j), r in where.items():
        if not states[i][1] <= true:
            continue
        def kill(a, weight):
            s, p = states[a]
            assert len(p) < K and not p <= true
            nxt = next(t for t in range(K) if not s >> t & 1)
            b = where[a, nxt]
            signed[b] += weight
            for child in np.where(B[b] < 0)[0]:
                kill(child, -weight * B[b, child])
        for a in np.where(B[r] < 0)[0]:
            if not states[a][1] <= true:
                kill(a, -signed[r]*B[r, a])
    for dual in (plain, signed):
        assert np.linalg.norm(np.asarray(dual) @ B-transfer) < 1e-12
    ev, V = np.linalg.eigh(B.T @ B)
    x = V[:, 0] * V[0, 0]
    assert np.linalg.norm(B @ x) < 1e-12 and ev[1] > 1e-4
    for amp, (s, p) in zip(x, states):
        target = (p <= true)/(sqrt(comb(K, len(p)))*(K+1))
        assert abs(amp-target) < 1e-12
    # Exact average reciprocal count at a uniform subset of the block.
    occ = Counter(s for s, _ in states)
    r = sum((F(1, n) for n in occ.values()), F())/len(occ)
    print("six tables", B.shape, "gap", round(ev[1], 8),
          "top", round(x[top], 9), "plain and local",
          *(round(np.linalg.norm(w), 8) for w in (plain, signed)), "reciprocal", r)
    assert r < 1


def independent(rows):
    basis = {}
    for v in rows:
        while v:
            pivot = v.bit_length()-1
            if pivot not in basis:
                basis[pivot] = v
                break
            v ^= basis[pivot]
    return list(basis.values())


def key(reader):
    """Find the two fixed inputs from the numbered checks, not a source key."""
    n = reader.n-2
    forced = [(m, a) for m, a in reader.equations if m.bit_count() == 1]
    assert len(forced) == 2
    free = ((1 << reader.n) - 1) ^ sum(m for m, a in forced)
    assert free.bit_count() == n
    z = sum(m*a for m, a in forced)
    assert all(m & ~free & (z ^ y) for m, y in reader.clauses)
    rows = [(m, a) for m, a in reader.equations if m.bit_count() > 1]
    assert all(not m & ~free for m, a in rows)
    assert len(rows) == len(independent(m for m, a in rows)) == n
    return free, rows


def sparse():
    """A 64-bit cyclic control, all pairs of the 580 recovered table IDs."""
    rng = Random(185145)
    n = 64
    marks = (0, 1, 4, 10, 18, 23, 25)
    masks = [sum(1 << ((i+j) % n) for i in marks) for j in range(n)]
    assert max((x & y).bit_count() for x, y in combinations(masks, 2)) == 1
    target = rng.getrandbits(n)
    rows = [2, 5] + [(m << 3) | parity(m & target) for m in masks]
    tabs = tables(n+2, [(1, 2, 3+i) for i in range(n)], rows)
    g, _ = public_graph(tabs, rng)
    reader = Reader(g)
    t = reader.tables
    full = solve(reader.n, reader.equations)
    assert len(reader.read(full)) == len(t)
    assert not g.subgraph(reader.read(full)).number_of_edges()
    free, equations = key(reader)
    assert len(t) == 9*n+4

    def stack(tab):
        return tuple(independent(m & free for tests in tab.values() for m, a in tests))

    def size(obs):
        m = 0
        for b in obs:
            m |= b
        while True:
            fs = [row for row, a in equations if (row & ~m).bit_count() <= 2]
            larger = m
            for row in fs:
                larger |= row
            if larger == m:
                break
            m = larger
        def count(obs):
            # Row rank of the observation on the solution affine space.
            return 1 << (len(independent([*fs, *obs]))-len(fs))
        return count
    layers = list(map(stack, t))
    cases = Counter()
    for a, b in combinations(layers, 2):
        c = size(a+b)
        assert c(a) == size(a)(a) and c(b) == size(b)(b)
        cases[c(a+b)] += 1
    assert sum(cases.values()) == comb(len(t), 2)
    print("cyclic", len(g), len(t), "two-table support counts", sorted(cases.items()))


def orbit(n, verify):
    """n even, every equation involves all bits except one.

    The idle cyclic space lies in the subspace fixed by permutations in
    true/complement coordinates. Use the normalized orbit sums on this space.
    """
    L = n-4
    sectors = [(k, b) for k in range(n+1) for b in range((k if k <= L else 0)+1)]
    idx = {s: i for i, s in enumerate(sectors)}
    N = len(sectors)
    A = np.zeros((N-1, N))
    w = np.zeros(N)
    for r, (k, b) in enumerate(sectors[:-1]):
        A[r, r] = sqrt(n-k)
        if (k+1, b) in idx:
            A[r, idx[k+1, b]] = -sqrt((n-k)*(k+1-b)/(k+1))
        if (k+1, b+1) in idx:
            A[r, idx[k+1, b+1]] = -sqrt((n-k)*(b+1)/(k+1))
        if k <= L:
            w[r] = sqrt(comb(k, b)) / 2**k
    if verify:
        assert n == 8
        verify_matrix(n, idx, A)
    H = A.T @ A
    _, sing, vt = np.linalg.svd(A, full_matrices=True)
    u = vt[::-1].T
    ev = np.r_[0., sing[::-1]**2]
    cutoff = 1/(4*L)
    P = u[:, ev <= cutoff]
    landed = P @ P[0]
    ideal = np.array([int(b == 0)/(n+1) for k, b in sectors])
    assert np.linalg.norm(H @ ideal) < 1e-12
    # The true signs require a pair of *actual* subsets partitioning the
    # entire set of n symbols, with no wrong record on either side.
    envelope = 0.
    for k in range(n+1):
        envelope += abs(landed[idx[k, 0]] * landed[idx[n-k, 0]])
    assert envelope <= np.dot(landed, landed) + 1e-12
    # Coherent zero-phase filter with a copied decision and uncomputed work.
    # Clean success amplitude at eigenvalue e is the all-zero probability,
    # not its square root. Avoid cancellation when this is very close to one.
    norm = n*(1 + 2*n)
    power = 1
    while power*power < 16*L*norm:
        power *= 2
    angles = np.arcsin(np.minimum(1, np.sqrt(ev/norm)))
    p = np.minimum(1, (np.sinc(power*angles/np.pi)/np.sinc(angles/np.pi))**2)**n
    clean = (u * p) @ u[0]
    dirty = 2 * np.dot(p*(1-p), u[0]**2)
    total = sqrt(2*np.linalg.norm(clean-w/(w @ w))**2+dirty)
    assert dirty >= 0 and 2*np.linalg.norm(clean)**2 + dirty <= 2+1e-11
    print(n, N, len(P[0]), power, "residual, landed, paired, top, dirty, joint",
          *("%.7g" % a for a in (np.linalg.norm(H @ w),
             np.linalg.norm(landed-w/(w @ w)), envelope, abs(landed[-1]), dirty, total)))


def verify_matrix(n, idx, A):
    rng = Random(844)
    t = dense(n, 73)
    g, _ = public_graph(t, rng)
    reader = Reader(g)
    mask, equations = key(reader)
    full = solve(reader.n, reader.equations)
    assert reader.accepts(full)
    for m, a in equations:
        assert (m & mask).bit_count() == n-1
    states = []
    for s in values(mask):
        # Implement the actual row closure on recovered, oriented symbols.
        m = s
        while True:
            prev = m
            for row, a in equations:
                if (row & ~m).bit_count() <= 2:
                    m |= row
            if m == prev:
                break
        assert (m == mask) == (s.bit_count() > n-4)
        states.extend((s, x) for x in ([s & full] if m == mask else values(s)))
    arr = {(s, x): i for i, (s, x) in enumerate(states)}
    tag = np.array([idx[s.bit_count(), (x ^ (s & full)).bit_count()] for s, x in states])
    size = np.bincount(tag)
    embed = np.eye(len(idx))[tag, :]/np.sqrt(size[tag, None])
    out = np.zeros_like(embed)
    rows = 0
    for i, (s, x) in enumerate(states):
        k = s.bit_count()
        for b in range(reader.n):
            u = 1 << b
            if not (mask & ~s & u):
                continue
            children = [arr[y] for y in [(s | u, x), (s | u, x | u)] if y in arr]
            ratio = sqrt((n-k)/(k+1))
            v = embed[i] - ratio*embed[children].sum(axis=0)
            out[i] += v
            out[children] -= ratio*v
            rows += 1
    miss = np.max(np.abs(out-embed @ (A.T @ A)))
    assert miss < 1e-12
    print("all sparse products", n, len(t), len(g), rows, len(arr), "agree below 1e-12")


if __name__ == '__main__':
    check_micro()
    sparse()
    for n in [8, 12, 16, 20, 24, 32, 40, 52, 64]:
        orbit(n, n == 8)
