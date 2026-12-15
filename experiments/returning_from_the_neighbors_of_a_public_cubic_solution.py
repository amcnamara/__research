"""Coherently reuse signed ternary reflections at one nonorthogonal angle.

Four source bits, one affine row or none. The only data operations of the
preparation are controlled OR reflections and their inverses. The planted
word is never passed to the circuit. Dense arithmetic is a small-instance
check of that circuit, not its implementation for growing sizes.
"""
from itertools import combinations, product
from math import exp, pi, sqrt, tanh
from random import Random

import numpy as np

from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from rotating_the_public_clauses_before_a_forced_reply import clause, rotation


def mv(rows, x):
    return sum(parity(row & x) << k for k, row in enumerate(rows))


def dual(rows, d):
    """Small-instance left inverse of the UNSIGNED incidence matrix."""
    return [next(i for i in range(1 << len(rows))
                 if all(parity(i & mv(rows, 1 << l)) == (k == l) for l in range(d)))
            for k in range(d)]


def examples(g, plant):
    """Construct a presentation. Coefficients of g are the action on y."""
    masks = [sum(1 << i for i in s) for s in combinations(range(4), 3)]
    inv = dual(masks, 4)
    d = len(g)
    chart = [sum(parity(a & v) << k for k, v in enumerate(g)) for a in inv]
    words = [mv(chart, y) for y in range(1 << d)]
    assert len(set(words)) == 1 << d
    assert [mv(masks, mv(chart, 1 << j)) for j in range(d)] == g
    assertion = [a for a in range(1, 16) if not any(parity(a & x) for x in words)]
    assert len(assertion) == 4-d
    assert set(words) == {x for x in range(16) if not mv(assertion, x)}
    signs = mv(masks, plant)
    clauses = []
    for i, a in enumerate(masks):
        s = tuple(j for j in range(4) if a >> j & 1)
        clauses.append(tuple(clause(s, b) for b in range(16) if b & ~a == 0 and
                             parity(b) != (signs >> i & 1)))
    return chart, assertion, clauses


def tilted(d, beta):
    t = rotation(exp(-beta))
    m = np.ones((1, 1))
    for _ in range(d):
        m = np.kron(m, t)
    return m


def operators(chart, groups, d, beta):
    """Dense orthogonalization of the actual OR dual frames."""
    words = [mv(chart, y) for y in range(1 << d)]
    size = len(words)
    dll = np.linalg.inv(tilted(d, beta)).T
    rows, ops, ors = [], [], []
    for group in groups:
        row = 0
        for lit in group[0]:
            row ^= chart[abs(lit)-1]
        rows.append(row)
        op = np.eye(size)
        for c in group:
            bad = [y for y, x in enumerate(words)
                   if not any((x >> (abs(i)-1) & 1) ^ (i < 0) for i in c)]
            basis, _ = np.linalg.qr(dll[:, bad])
            ref = np.eye(size)-2*basis @ basis.T
            ors.append(ref)
            op = op @ ref
        assert np.linalg.norm(op.T @ op-np.eye(size)) < 1.e-12
        ops.append(op)
    return rows, ops, ors


def phase(ops, mask):
    p = np.eye(len(ops[0]))
    for i, op in enumerate(ops):
        if mask >> i & 1:
            p = p @ op
    return p


def read(ops):
    """Hadamard, controlled product, Hadamard on each syndrome register."""
    n, D = len(ops), len(ops[0])
    H = np.eye((1 << n)*D)
    for i, op in enumerate(ops):
        r = np.zeros_like(H)
        for a in range(1 << n):
            sa = slice(a*D, (a+1)*D)
            c = a ^ (1 << i)
            sc = slice(c*D, (c+1)*D)
            r[sa, sa] = (np.eye(D)+op)/2
            r[sc, sa] = (np.eye(D)-op)/2
        H = r @ H
    return H


def pair(rows, w, j, L):
    sel = [i for i, row in enumerate(rows) if row >> j & 1]
    p = parity(L[j] & w)
    zero = [i for i in sel if (w >> i & 1) == p]
    one = [i for i in sel if (w >> i & 1) != p]
    if zero and one:
        return zero[0], one[0]


def steps(chart, groups, d, beta, *, wrong=False):
    rows, ops, ors = operators(chart, groups, d, beta)
    L = dual(rows, d)
    D = 1 << d
    work = 1 << len(rows)
    turns = []
    for j in range(1, d):
        # Record w + g_j z_j, invariant at the two ends of this edge.
        V = read(ops) if wrong else read([phase(ops, (1 << i) ^ (L[j] if row >> j & 1 else 0))
                  for i, row in enumerate(rows)])
        block = np.eye(len(V))
        for w in range(work):
            ab = pair(rows, w, j, L)
            if ab is None:
                continue
            a, b = ab
            ba = ops[b] @ ops[a]
            section = slice(D*w, D*(w+1))
            block[section, section] = ba @ ba
        A = V.T @ block @ V
        Z = np.kron(np.eye(work), phase(ops, L[j]))
        # This phase is obtained independently of V and works on dirty work.
        turns.append(A @ Z @ A.T @ Z.T)
    return rows, phase(ops, L[0]), turns, ors


def make_reader(chart, groups, d, N):
    """Return the physical circuit, never a normalized success state."""
    beta = pi/(32*N)
    rows, guard, turns, ors = steps(chart, groups, d, beta)
    size, anc = 1 << d, 1 << len(groups)
    i = np.eye(size)
    # Store the first residual bit with a separate Hadamard test.
    pre = np.block([[i+guard, i-guard], [i-guard, i+guard]])/2
    forward = pre.reshape(2, size, 2, size).transpose(0, 2, 1, 3)
    V = np.zeros((2*anc*size, 2*anc*size))
    for u, v in product(range(2), repeat=2):
        V[u*anc*size:(u+1)*anc*size, v*anc*size:(v+1)*anc*size] = np.kron(
            np.eye(anc), forward[u, v])
    for turn in turns:
        V[anc*size:] = np.linalg.matrix_power(turn, N) @ V[anc*size:]
    assert np.linalg.norm(V.T @ V - np.eye(len(V)), ord=np.inf) < 1.e-8
    start = np.zeros(len(V))
    start[:size] = 1/sqrt(size)
    out = V @ start
    branch = out[anc*size:anc*size+size]
    passes = start[:size]
    for ref in ors:
        passes = (passes + ref @ passes)/2
    return beta, rows, V, start, branch, passes


def derivative_test(chart, groups, d, yes):
    size, anc = 1 << d, 1 << len(groups)
    step = 2.e-6
    rows, _, Aa, _ = steps(chart, groups, d, step)
    _, _, Ab, _ = steps(chart, groups, d, -step)
    L = dual(rows, d)
    true = next(y for y in range(size) if mv(chart, y) == yes)
    missing = 0
    for j, (a, b) in enumerate(zip(Aa, Ab), 1):
        actual = ((a-b)/(2*step))[:, :size]
        predicted = np.zeros((size*anc, size))
        for v in range(size):
            z = v ^ true
            if pair(rows, mv(rows, z), j, L) is None:
                missing += 1
                continue
            predicted[v, v ^ (1 << j)] = 8*(-1)**(z >> j & 1)
        assert np.linalg.norm(actual-predicted) < 1.e-7
    if d == 3:
        # A record of w itself carries a which-endpoint label after
        # trying to uncompute. Check the entire extra frequency of work.
        _, _, Ap, _ = steps(chart, groups, d, step, wrong=True)
        _, _, Bp, _ = steps(chart, groups, d, -step, wrong=True)
        for j, (a, b) in enumerate(zip(Ap, Bp), 1):
            got = ((a-b)/(2*step))[:, :size]
            expct = np.zeros_like(got)
            for y in range(size):
                z = y ^ true
                if pair(rows, mv(rows, z), j, L) is not None:
                    expct[mv(rows, 1 << j)*size + y, y ^ (1 << j)] = 8*(-1)**(z >> j & 1)
            assert np.linalg.norm(expct) >= 8
            assert np.linalg.norm(got - expct) < 1.e-7
            assert np.linalg.norm(got[:size]) < 1.e-7
    return missing


def check_phase(body, chart, assertion, d, V, start, hit, plant):
    """Both signs with an actual clean return. Other masks use the same two characters."""
    size = 1 << d
    r = Random(177310)
    active = [a << 1 for a in assertion]
    A = active + [r.getrandbits(5) for _ in range(body.q-1-len(active))]
    answer = body.field.tag(plant, body.t)
    assert body.field.unpack(answer, body.t) == [plant]
    h0 = r.getrandbits(body.D)
    h1 = h0 ^ 1
    # Signed activation check for each of these two masks and both polarities.
    for h, z in product([h0, h1], range(2)):
        seed = body.history(len(active), 4, A, h, z)
        trials = public_rows(body, None, seed)
        for b, trial in enumerate(trials):
            lift = body.complete(seed, b, [plant])
            assert verify(body, seed, b, trial, lift) == (
                plant in {mv(chart, y) for y in range(size)} and b == z ^ parity(h & answer))

    # Keep the first six independent mask qubits in superposition. The
    # result should live at just the bottom six bits of the tag on clean return.
    good = np.zeros(len(V), dtype=bool)
    for y in range(size):
        x = mv(chart, y)
        good[len(V)//2 + y] = body.verified(x) and not mv(assertion, x)
    masks = np.arange(64)
    phases = (-1.)**np.bitwise_count(masks & answer)
    signs = np.concatenate((phases, -phases))
    arrived = V @ start
    W = np.broadcast_to(arrived[:, None, None], (len(arrived), 128, 2)).copy()/sqrt(2)
    W[~good, :, 1] *= -1
    W[good] *= signs[:, None]
    W[:, 64:] *= -1
    # Hadamard on the coin and actual inverse of the instrument.
    W = np.stack([W.sum(axis=2), W[:, :, 0]-W[:, :, 1]], axis=2)/sqrt(2)
    W = (V.T @ W.reshape(len(V), -1)).reshape(W.shape)
    assert np.max(abs((W**2).sum(axis=(0, 2))-1)) < 1.e-9
    clean = start @ W[:, :, 0]
    assert np.max(abs(clean - np.tile(phases*hit, 2))) < 1.e-10
    h = (-1.)**np.bitwise_count(masks[:, None] & masks)
    spectrum = h @ (clean[:64]+clean[64:])/128
    actual = np.zeros(64)
    actual[answer & 63] = hit
    assert np.linalg.norm(spectrum-actual) < 1.e-10


def examine(g, plant, repeat, physical=False):
    chart, assertion, groups = examples(g, plant)
    body = HashBody(4, [c for sub in groups for c in sub])
    d = len(g)
    D = 1 << d
    assert [x for x in range(16) if body.verified(x)] == [plant]
    sol = [y for y in range(D) if mv(chart, y) == plant]
    missing = derivative_test(chart, groups, d, plant) if sol else None
    print("layout", g, "planted", plant, "names", body.n, "missing", missing)
    for N in repeat:
        beta, rows, V, start, branch, passes = make_reader(chart, groups, d, N)
        hit = 0.
        if sol:
            true = sol[0]
            near = np.zeros(D)
            near[true ^ 1] = 1/sqrt(2)
            dist = np.linalg.norm(branch-near)
            target = tilted(d, beta)[:, true]
            assert abs(target @ branch) < 1.e-10
            hit = branch[true]**2
            tau = tanh(beta/2)
            if len(g) == 3 and N >= 256:
                assert abs(branch[true]/tau + 1/sqrt(2)) < .01
                assert hit > tau**2/4
            print(" N", N, "hit %.8g near error %.6g hit/tau^2 %.8g pass hit %.8g" %
                  (hit, dist, hit/(tau**2), passes[true]**2))
        if physical:
            check_phase(body, chart, assertion, d, V, start, hit, plant)
    return missing


if __name__ == "__main__":
    g = [2, 7, 14]
    chart, _, _ = examples(g, 0)
    print("tilted computational coefficients and full clock")
    for y in [0, 5, 7]:
        examine(g, mv(chart, y), [2, 8, 64, 256, 1024], physical=True)
    dead = next(x for x in range(16) if x not in {mv(chart, y) for y in range(8)})
    examine(g, dead, [64], physical=True)
    print("dead trial returned zero clean contribution")
    # An identity action in syndrome coordinates leaves no pair to exchange.
    assert examine([1, 2, 4, 8], 11, [32, 256]) == 48
    examine([2, 7, 14, 13], 11, [32, 256])
