"""Check the residual phase of two physical readings at the same public hash.

Every triple forbids the seven patterns different from the planted pattern.
Once a clean parity on the full punctured cube has been synthesized, forgetting
its global phase on that cube loses the orientation except on a single ray.
"""
from fractions import Fraction
from itertools import combinations, product
from math import sqrt, tanh, log

import numpy as np

from copying_oblique_labels_of_public_clause_violations import Gates
from erasing_a_neighbor_direction_with_the_public_source_verifier import (
    D, N, I, BETA, HIST, CH, UNITS, chart)
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from returning_from_the_neighbors_of_a_public_cubic_solution import dual, tilted
from rotating_the_public_clauses_before_a_forced_reply import clause


def clauses(w):
    by_pattern = {}
    for t in combinations(range(6), 3):
        mask = sum(1 << k for k in t)
        for z in range(1, 64):
            if z & ~mask == 0:
                by_pattern[t, z] = clause(t, w ^ z)
    return by_pattern


def signs(R, b, source, W, obs, relative):
    # Absolute reads inspect actual signs. Relative reads group only by
    # pattern index, without knowing the planted values.
    parts = []
    for i in range(6):
        a, b0 = [obs.support((I-obs.ref[c])/2 for (t, z), c in source.items()
                             if i in t and (z >> i & 1 if relative else
                                 int(-(i+1) in c)) == value) for value in range(2)]
        parts.append((a-b0)@np.linalg.pinv(a+b0, rcond=1.e-10, hermitian=True))
    all_signs = [W]
    for row in dual(R, D):
        u = W if relative else W*(-1)**parity(b & row)
        for i, a in enumerate(parts):
            if row >> i & 1:
                u = a@u
        all_signs += [u@a for a in all_signs]
    Q = sum(o.T@o for o in all_signs)/N
    h, v = np.linalg.eigh(Q)
    keep = h > 1.e-8
    assert keep.sum() == N-1
    plus = (v[:, keep]*np.sqrt(h[keep]))@v[:, keep].T
    minus = (v[:, keep]/np.sqrt(h[keep]))@v[:, keep].T
    return Q, [I-W+plus@o@minus for o in all_signs]


def read(P, relative, absolute, u):
    # Five controlled comparisons and their full inverse on both outcomes.
    def act(v, back=False):
        for j in (reversed(UNITS) if back else UNITS):
            h = relative[j]@absolute[j]
            if back:
                h = h.T
            other = h@v
            v = (v+other)/2 + ((v-other)/2)[:, np.arange(N) ^ j]
        return v

    x = np.zeros((N, N))
    x[:, 0] = 1/sqrt(N)
    v = act(x)
    assert np.linalg.norm(act(v, True)-x) < 1.e-8
    expected = np.zeros_like(x)
    expected[:, u] += P@x[:, 0]
    expected[:, 0] += (I-P)@x[:, 0]
    assert np.linalg.norm(expected-v) < 1.e-8
    return np.linalg.norm(v[:, u])**2


def lifted(source, u, words):
    body = HashBody(6, list(source.values()))
    count = 0
    for mask, z in product([387, 1192], range(2)):
        h = body.history(1, 4, HIST, mask, z)
        target = z ^ parity(body.field.tag(words[u], body.t) & mask)
        for bit, test in enumerate(public_rows(body, None, h)):
            for j, x in enumerate(words):
                assert verify(body, h, bit, test, body.complete(h, bit, [x])) == (
                    j == u and bit == target)
                count += 1
    return body.n, len(body.base), count


def clean_one_index(absolute, relative, u, words):
    # Use one coherent call per convention on the whole Fourier index.
    # The printed extensions were checked separately by lifted().
    F = CH/sqrt(N)
    x = np.zeros((N, N))
    x[:, 0] = 1/sqrt(N)
    paired = np.stack([r@a for a, r in zip(absolute, relative)])

    def run(state, back=False):
        p = paired.transpose(0, 2, 1) if back else paired
        return np.einsum('pij,jp->ip', p, state@F)@F

    t = run(x)
    assert np.linalg.norm(run(t, True)-x) < 1.e-8
    # Fair failure coin. Its inverse Hadamard makes the failed component
    # orthogonal to the clean one for every polarity.
    ok = t.copy()
    ok[:, np.arange(N) != u] = 0
    yes, no = run(ok, True), run(t-ok, True)
    assert abs(np.linalg.norm(yes)**2 + np.linalg.norm(no)**2 - 1) < 1.e-8
    value = np.sum(yes*x)
    assert abs(value-np.linalg.norm(ok)**2) < 1.e-8
    # At fixed true word, a sign acts as a scalar on the entire yes slice.
    assert words.count(words[u]) == 1
    return value


def joint_law(n):
    # Exact forced mass by dimension. Uniform random affine offset in
    # the output chart. Width zero has both the u=0 and v<4 chances.
    q = 1 << (n+1).bit_length()
    rank = [Fraction(i == n) for i in range(n+1)]
    forced = [Fraction(0) for _ in rank]
    for m in range(q):
        width = Fraction(q-4, q*q) + (Fraction(4, q) if m == 0 else 0)
        trial = [Fraction(0) for _ in rank]
        for d, p in enumerate(rank):
            forced[d] += width*p*Fraction(1, 2**m)
            trial[d] += p*Fraction(1, 2**d)
            if d:
                trial[d-1] += p*(1-Fraction(1, 2**d))
        rank = trial
        assert sum(rank) == 1
    total = sum(forced)
    assert total == Fraction(4, q) + Fraction(q-4, q*q)*sum(
        Fraction(1, 2**m) for m in range(q))
    t = tanh(log(n)/n)
    mu = sum(float(p/total)*(1-(1-2.**-d)*((1+t)/2)**d)
             for d, p in enumerate(forced))
    print("whole law", n, "force", total, "clean sign %.10g" % mu)
    return mu


def main():
    R, b, words = chart(31, False)
    D0 = tilted(D, -BETA)
    V = tilted(D, BETA)
    err = np.zeros((N, N))
    score, counts, one, blind = [], [], [], []
    for u in range(N):
        table = clauses(words[u])
        gates = Gates(D0, words, table)
        W = gates.support((I-A)/2 for A in gates.ref.values())
        proj = np.outer(V[:, u], V[:, u])
        assert np.linalg.norm(I-W-proj) < 1.e-8
        q, absolute = signs(R, b, table, W, gates, False)
        c, relative = signs(R, b, table, W, gates, True)
        assert np.linalg.norm(q-c) < 1.e-8
        sel = [j for j in range(N) if j != u]
        x, _, y = np.linalg.svd(D0[:, sel], full_matrices=False)
        T = (x@y)@I[sel]
        err += (T-I).T@(T-I)/N
        for i, (a, r) in enumerate(zip(absolute, relative)):
            sign = CH[i, u]
            assert np.linalg.norm(a-((T*CH[i])@T.T+proj)) < 1.e-8
            assert np.linalg.norm(r-(sign*a+(1-sign)*proj)) < 1.e-8
            if sign < 0:
                assert np.linalg.norm(r+a) > 1.99
        score.append(read(W, relative, absolute, u))
        assert abs(clean_one_index(absolute, relative, u, words)-score[-1]) < 1.e-8
        # With the phase dropped, each comparison is a global sign on
        # the entire accessible image. Check on the actual start.
        o = np.ones(N)/sqrt(N)
        one.append(np.linalg.norm(proj@o)**2)
        blind.append(abs(o@relative[1]@absolute[1]@o)**2)
        if u in (0, 15):
            counts.append(lifted(table, u, words))
    assert min(score) > .85
    print("public", counts, "relative identities", N*N)
    print("rms maximum %.10f ray probability %.10f" %
          (sqrt(np.linalg.eigvalsh(err).max()), np.mean(one)))
    print("control min %.10f mean %.10f bare squared overlap %.10f" %
          (min(score), np.mean(score), min(blind)))
    assert abs(min(blind)-(1-2*np.mean(one))**2) < 1.e-8


if __name__ == "__main__":
    main()
    assert min(joint_law(n) for n in (6, 12, 30, 60)) > .8
