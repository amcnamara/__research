"""Moving OR-projectors in a chosen affine chart of the public hash.

Dense QR and an exact conditioned-mask mean on a small source. A separate
large chart evaluates the populated Fourier space exactly up to rounding.
That chart tests repeated sweeps and the error expansion at a known slope.
"""
from itertools import combinations, product
from math import exp, log, sqrt
from random import Random

import numpy as np

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from rotating_the_public_clauses_before_a_forced_reply import clause


def span(masks):
    elements = [0]
    for row in masks:
        if row not in elements:
            elements += [x ^ row for x in elements]
    return elements


def rank(masks):
    pivots = {}
    for x in masks:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def hadamard(n):
    a = np.arange(1 << n)
    return 1. - 2*np.bitwise_count(a[:, None] & a[None, :]) % 4


def pullback(row, masks, constant):
    b = sum((int(lit < 0) ^ (constant >> (abs(lit)-1) & 1)) << i
            for i, lit in enumerate(row))
    rows = tuple(masks[abs(lit)-1] for lit in row)
    assert rank(rows) == 3
    return rows, b


class Check:
    """Given frequency index s, its actual weight need not be |s|."""

    def __init__(self, idx, b, weights, d):
        offsets = np.array(span(idx))
        s = np.arange(len(weights))
        representatives = s[np.min(s[:, None] ^ offsets, axis=1) == s]
        self.orbits = representatives[:, None] ^ offsets
        assert np.array_equal(np.sort(self.orbits.flatten()), s)
        self.w = weights[self.orbits] - d/2
        self.signs = np.array([(-1)**parity(b & j) for j in range(8)])
        self.idx, self.b = idx, b

    def step(self, v, beta, clip=False, strength=1.):
        # The forbidden line is proportional to u^(-weight) times
        # its sign character, u = exp(-beta). Only relative scales matter.
        e = self.w * beta
        if clip:
            e[self.orbits == 0] = 0.
        f = np.exp(e-e.max(axis=1, keepdims=True))*self.signs
        f /= np.linalg.norm(f, axis=1, keepdims=True)
        blocks = v[self.orbits]
        out = np.empty_like(v)
        out[self.orbits] = blocks - strength*f*(blocks*f).sum(axis=1, keepdims=True)
        return out

    def qr(self, H, beta):
        bad = [y for y in range(len(H))
               if all(parity(a & y) == ((self.b >> i) & 1) for i, a in enumerate(self.idx))]
        assert len(bad)*8 == len(H)
        # Orthogonalize the full dual frame. No orbit formula here.
        ww = np.bitwise_count(np.arange(len(H)))
        vectors = np.exp(beta*ww[:, None])*H[:, bad]
        q, _ = np.linalg.qr(vectors)
        return q


def vacuum_vector(K):
    v = np.zeros(K)
    v[0] = 1.
    return v


def sweep(v, checks, schedule, width=None):
    """Truncate after every step to the last width distinct checks."""
    sequence = []
    records = []
    for i, beta in schedule:
        before = v @ v
        w = checks[i].step(v, beta)
        if width is not None:
            if i in sequence:
                sequence.remove(i)
            sequence.append(i)
            sequence = sequence[-width:]
            keep = list(set(span(a for j in sequence for a in checks[j].idx)))
            v = np.zeros_like(w)
            v[keep] = w[keep]
        else:
            v = w
        records.append(before - v @ v)
    return v, np.array(records)


def small():
    """All source variables occur. Data generation is separate from the readout."""
    rng = Random(143)
    n, d = 10, 8
    # K maps the free y into the x register. Recover its two check rows.
    while True:
        K = [rng.getrandbits(d) for _ in range(n)]
        if (rank(K) == d and min(rank(trio) for trio in combinations(K, 3)) == 3):
            break
    offset = rng.getrandbits(n)
    hash_masks = [i for i in range(1, 1 << n)
                  if all(parity(i & sum(((x >> j) & 1) << k for k, x in enumerate(K))) == 0
                         for j in range(d))]
    assert len(hash_masks) == 3
    active = [(i << 1) | parity(i & offset) for i in hash_masks[:2]]
    X = [offset ^ sum(parity(x & y) << j for j, x in enumerate(K)) for y in range(1 << d)]
    assert sorted(X) == [x for x in range(1 << n)
                         if not any(parity(a & (2*x+1)) for a in active)]
    scopes = [tuple(sorted((i, (i+1) % n, (i+4) % n))) for i in range(n)]
    while True:
        clauses = []
        for s in scopes:
            for bad in rng.sample(range(8), 3):
                clauses.append(clause(s, sum(((bad >> i) & 1) << j for i, j in enumerate(s))))
        sats = [y for y, x in enumerate(X)
                if all(any(((x >> (abs(k)-1)) & 1) ^ (k < 0) for k in c) for c in clauses)]
        if len(sats) == 2:
            break
    body = HashBody(n, clauses)
    tags = [body.field.tag(x, body.t) for x in X]
    assert sats == [i for i, x in enumerate(X) if body.verified(x)]
    h = rng.getrandbits(body.D)
    while parity(h & (tags[sats[0]] ^ tags[sats[1]])):
        h = rng.getrandbits(body.D)
    A = active + [rng.getrandbits(n+1) for _ in range(body.q-3)]
    for z in (0, 1):
        seed = body.history(2, 4, A, h, z)
        trials = public_rows(body, None, seed)
        for b, trial in enumerate(trials):
            for y in sats:
                lift = body.complete(seed, b, [X[y]])
                assert verify(body, seed, b, trial, lift) == (b == z ^ parity(h & tags[y]))
    weights = np.bitwise_count(np.arange(1 << d)).astype(float)
    checks = [Check(*pullback(c, K, offset), weights, d) for c in clauses]
    H = hadamard(d)/sqrt(1 << d)
    schedule = [(i % len(checks), (59-i)/39) for i in range(60)]
    inc = vacuum_vector(len(H))
    a, b = inc.copy(), inc.copy()
    max_err = 0.
    for i, beta in schedule:
        q = checks[i].qr(H, beta)
        b = b - q @ (q.T @ b)
        a = checks[i].step(a, beta)
        max_err = max(max_err, np.linalg.norm(a-b))
    assert max_err < 3e-11
    exact, failures = sweep(inc, checks, schedule)
    word = (H @ exact)**2
    assert abs(sum(failures) + sum(word)-1) < 1e-12
    assert np.linalg.norm(exact-a) < 1e-13
    # For a uniform mask conditioned on both answers agreeing the signed
    # score of one raw measurement is precisely its mass on those two tags.
    assert len(set(tags)) == len(tags)
    print("actual", body.n, "tag length", body.D, "witnesses", [X[i] for i in sats],
          "pass %.9g raw/verified %.9g QR error < 3e-11" % (sum(word), word[sats].sum()))
    for width in (1, 2, 3, 6, 12, 30):
        cut, stopped = sweep(inc, checks, schedule, width)
        tv = (np.abs(stopped-failures).sum() + np.abs((H @ cut)**2 - word).sum())/2
        if width == len(checks):
            assert tv < 1e-11
            tv = 0.
        print(" small width", width, "TV %.8g" % tv)

    # Positive weak attenuation is a mixture of *vectors*. Replacing it
    # by a mixture of probabilities can change even the total pass mass.
    mini = schedule[31:38]
    v, f, mixed, p = inc.copy(), np.zeros_like(inc), 0., .6
    for i, beta in mini:
        v = checks[i].step(v, beta, strength=p)
    for bits in product(range(2), repeat=len(mini)):
        wt = p**sum(bits)*(1-p)**(len(bits)-sum(bits))
        out, _ = sweep(inc, checks, [a for a, b in zip(mini, bits) if b])
        f += wt*out
        mixed += wt*out @ out
    assert np.linalg.norm(v-f) < 1e-12
    assert mixed > v @ v + 1.e-4
    print("weak vector pass %.10f probability mixture %.10f" % (v @ v, mixed))


def compressed():
    """A particular legal chart with d+12 names, 12 dependent by hash.

    The first twelve names are the equations' left sides. The Walsh index
    records any sum of their masks, leaving all other directions empty.
    """
    a = 12
    rng = Random(179)
    cols = [j for j in range(1 << a)] + [rng.getrandbits(a) for _ in range(37)]
    d = len(cols)
    # Activation x_i=K_i y can be written by 12 actual hash equations.
    K = [sum(((v >> i) & 1) << j for j, v in enumerate(cols)) for i in range(a)]
    hash_rows = [((1 << i) | (K[i] << a)) << 1 for i in range(a)]
    assert rank(hash_rows) == a
    ys = span(K)
    assert len(ys) == 1 << a
    y = rng.getrandbits(d)
    x = (y << a) | sum(parity(y & row) << i for i, row in enumerate(K))
    assert all(parity(row & (2*x+1)) == 0 for row in hash_rows)
    weights = np.array([s.bit_count() for s in ys])
    # The first two sweeps use overlapping signed triples and repeated labels.
    singles = [1 << i for i in range(a)]
    checks = [Check((singles[i], singles[(i+1) % a], singles[(i+3) % a]),
                    1+((i*5) % 7), weights, d) for i in range(a)]
    print("large chart", d, len(weights), "weights", min(weights[1:]), max(weights[1:]))
    dev = max(abs(weights[1:] - d/2))
    basis = weights - d/2
    basis[0] = 0.
    o = vacuum_vector(len(weights))
    s = 4
    for count in (60, 480):
        order = []
        while len(order) < count:
            recent = rng.sample(range(a), a)
            order.extend(recent + [recent[-1]]*3)
        schedule = [(i, .003*(1-j/(count-1))) for j, i in enumerate(order)]
        k0 = schedule[0][1]*dev
        restored = np.zeros_like(o)
        vec = o.copy()
        # q(t) is the exact clipped prefix. Running the sum of the last
        # differences through subsequent clipped matrices reconstructs vec.
        q = o.copy()
        prev = np.ones_like(o)
        z = [o.copy()] + [np.zeros_like(o) for _ in range(s)]
        ideal = o.copy()
        losses = 0.
        for t, (i, beta) in enumerate(schedule):
            check = checks[i]
            clipped = lambda v: check.step(v, beta, clip=True)
            old = vec
            vec = check.step(old, beta)
            inj = vec - clipped(old)
            assert np.linalg.norm(np.delete(inj, check.orbits[0])) < 1.e-13
            restored = clipped(restored) + inj
            q = clipped(q)
            assert np.linalg.norm(q+restored-vec) < 1e-11
            # Split z into low perturbation orders. The initial row is
            # the Fourier vacuum, so the first rescaling fixes this input.
            diag = np.exp(-beta*basis)
            exact = lambda v: clipped(prev*v)/diag
            base = lambda v: check.step(v, 0.)
            clean = list(map(base, z))
            z = [clean[0]] + [clean[j+1]+exact(z[j])-clean[j] for j in range(s)]
            losses += np.linalg.norm(exact(ideal)-base(ideal))
            ideal = base(ideal)
            prev = diag
        assert losses < sqrt(a)*3*(exp(3*k0)-1)
        partial = np.cumsum(z, axis=0)
        remainders = np.linalg.norm(partial-q, axis=1)
        assert remainders[-1] < 1.e-6
        assert np.linalg.norm(restored) > .001
        print(" repeated", count, "pass %.9g first changes %.8g vacuum clip error %.8g"
              % (vec @ vec, losses, np.linalg.norm(restored)),
              "orders", " ".join("%.4g" % x for x in remainders))


if __name__ == "__main__":
    small()
    compressed()
