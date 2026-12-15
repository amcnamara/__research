"""A moving public reflection schedule, with the whole control space.

The analytic prefix sampler does not know the endpoints. This small test
enumerates them separately to audit its claimed probabilities and costs.
"""
from itertools import combinations
from math import sqrt, tanh
from random import Random

import numpy as np

from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from returning_from_the_neighbors_of_a_public_cubic_solution import mv
from rotating_the_public_clauses_before_a_forced_reply import clause
from simulating_a_moving_clause_filter_in_the_public_hash_basis import (
    Check, hadamard, pullback, rank,
)


def independent(items):
    rows = []
    for p in items:
        if rank(rows+[p]) > len(rows):
            rows.append(p)
    return rows


def public(n, d):
    r = Random(990416)
    while True:
        chart = [r.getrandbits(d) for _ in range(n)]
        w = mv(chart, (1 << d)-1)
        if (w.bit_count() == n//2 and rank(chart) == d and
                all(rank(t) == 3 for t in combinations(chart, 3))):
            break
    b = r.getrandbits(n)
    plant = b ^ mv(chart, r.getrandbits(d))
    rows = independent(p for p in range(1 << n)
                       if p.bit_count() == 3 and not parity(p & w))
    assert len(rows) == n-1
    source = []
    for row in rows:
        s = [i for i in range(n) if row >> i & 1]
        source += [clause(s, c) for c in range(1 << n)
                   if c & ~row == 0 and parity(c) != parity(plant & row)]
    B = HashBody(n, source)
    words = [b ^ mv(chart, y) for y in range(1 << d)]
    sols = [y for y, x in enumerate(words) if B.verified(x)]
    assert {words[y] for y in sols} == {plant, plant ^ w}
    assert sols[0] ^ sols[1] == (1 << d)-1
    basis = independent(q for q in range(1 << n)
                        if all(not parity(q & (x ^ b)) for x in words))
    assert len(basis) == n-d
    active = [(a << 1) | parity(a & b) for a in basis]
    assert all(not mv(active, (x << 1)+1) for x in words)
    A = active + [r.getrandbits(n+1) for _ in range(B.q-1-len(active))]
    tags = [B.field.tag(words[y], B.t) for y in sols]
    for opposite in [0, 1]:
        h = r.getrandbits(B.D)
        while parity(h & (tags[0] ^ tags[1])) != opposite:
            h = r.getrandbits(B.D)
        for z in (0, 1):
            seed = B.history(len(active), 4, A, h, z)
            for ans, trial in enumerate(public_rows(B, None, seed)):
                passes = 0
                for y, tag in zip(sols, tags):
                    lift = B.complete(seed, ans, [words[y]])
                    ok = verify(B, seed, ans, trial, lift)
                    assert ok == (ans == (z ^ parity(h & tag)))
                    passes += ok
                assert passes == (1 if opposite else 2*int(ans == (z ^ parity(h & tags[0]))))
    print("names", B.n, "clauses", len(source), "tags", B.D, "words", sorted(words[y] for y in sols))
    weights = np.bitwise_count(np.arange(1 << d)).astype(float)
    checks = [Check(*pullback(c, chart, b), weights, d) for c in source]
    return checks, sols


def rays(dists, beta):
    t = tanh(beta/2)
    return t**dists/(1+t*t)**((dists.shape[1].bit_length()-1)/2)


def run(d, inputs, weights, beta0, steps):
    checks, sols = inputs
    H = hadamard(d)/sqrt(1 << d)
    r = Random(42)
    # State is Walsh index by work basis. All four work states remain.
    state = np.zeros((1 << d, 4))
    state[0, 0] = 1.
    radii = np.bitwise_count(np.arange(1 << d)[None, :] ^ np.array(sols)[:, None])
    words = H @ state
    total = np.zeros(len(weights))
    tails = np.zeros(len(weights))
    errors = np.zeros(len(weights))
    previous = beta0
    rold = rays(radii, previous)
    old = first = np.linalg.norm(rold @ words)
    for step in range(steps+1):
        beta = beta0*(1-step/steps)**2
        now = rays(radii, beta)
        chord = now-rold
        for l, rad in enumerate(weights):
            inside = radii <= rad
            assert (inside.sum(axis=0) <= 1).all()
            mass = np.linalg.norm(words[inside.any(axis=0)])**2
            local = np.linalg.norm((chord*inside) @ words)
            assert local <= (previous-beta)*sqrt(d*mass)/2 + 3e-13
            total[l] += (previous-beta)*mass
            tails[l] += np.linalg.norm(chord*(1-inside))
            errors[l] += np.linalg.norm((chord*(1-inside)) @ words)
            assert np.linalg.norm(now @ words) <= old + local + np.linalg.norm(chord*(1-inside)) + 3e-13
        if step == steps:
            break
        prior = np.linalg.norm(now @ words)
        # Repeat the same-slope visits before each next change.
        seq = r.sample(range(len(checks)), 9)
        for i in seq + [seq[-1]]*3:
            h = np.array([r.uniform(-1, 1) for _ in range(4)])
            h /= np.linalg.norm(h)
            state -= 2*np.outer(state @ h, h)
            for a in [1, 3]:
                v = state[:, a].copy()
                state[:, a] = 2*checks[i].step(v, beta)-v
        words = H @ state
        old = np.linalg.norm(now @ words)
        assert abs(old-prior) < 3e-12
        assert abs(np.linalg.norm(state)-1) < 4e-12
        previous = beta
        rold = now
    hit = np.linalg.norm(words[sols])**2
    prefix = total/beta0
    bound = first + tails + beta0/2*np.sqrt(d*prefix)
    assert np.all(sqrt(hit) <= bound + 3e-12)
    print("visits", steps*12, "beta", beta0, "start %.7g raw %.9g" % (first, hit))
    print(" prefix", " ".join("%.6g" % x for x in prefix),
          "tail", " ".join("%.4g" % x for x in tails),
          "actual tail", " ".join("%.4g" % x for x in errors))
    print(" norm bound", " ".join("%.6g" % x for x in bound))


if __name__ == "__main__":
    d = 9
    setup = public(12, d)
    for u, num in [(.08, 8), (.08, 60), (.5, 32), (1., 16)]:
        run(d, setup, [1, 2, 3, 4], u, num)
    # If the two solutions are two coordinates apart, their one-bit
    # derivatives have two entries in common. A factor for overlap is needed.
    change = (np.bitwise_count(np.arange(1 << d)[None, :] ^ np.array([0, 3])[:, None]) == 1)/2
    peak = np.linalg.eigvalsh(change @ change.T)[-1]
    assert abs(peak-(d+2)/4) < 1.e-12
    print("overlap control", peak, ">", d/4)
