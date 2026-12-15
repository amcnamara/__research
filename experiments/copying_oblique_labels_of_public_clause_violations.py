"""Controlled reflections of actual ternary violations at beta = log(n)/n.

The dense checks verify the matrices to be implemented (including clock
inversion, polar transformation and the final inverse), not the gate synthesis
or a runtime estimate from small sizes. Work indices precede the free index.
"""
from itertools import combinations, product
from math import atan2, cos, exp, log, log1p, pi, sin, sqrt, tanh
from random import Random

import numpy as np

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from returning_from_the_neighbors_of_a_public_cubic_solution import dual, mv, tilted
from rotating_the_public_clauses_before_a_forced_reply import clause


def source(d, plant, extra):
    triples = list(combinations(range(d), 3))
    rows = [sum(1 << i for i in s) for s in triples]
    rules = [clause(s, b) for s, a in zip(triples, rows) for b in range(1 << d)
             if not b & ~a and parity(b) != parity(a & plant)]
    seen = {}
    n = d+extra
    for g in range(d, n):
        others = [i for i in range(n) if i != g]
        for i, j in zip(others, others[1:]+others[:1]):
            for u, v in product(range(2), repeat=2):
                c = clause(sorted([g, i, j]), (1 << g) | (u << i) | (v << j))
                seen[g, i, u, v] = c
    return rows, rules, seen


def violated(c, x):
    return not any((x >> (abs(i)-1) & 1) ^ (i < 0) for i in c)


class Gates:
    """Evaluate the support and kernel projections of finite sums."""
    def __init__(self, D, words, guards):
        self.eye = np.eye(len(words))
        self.gap = 1.
        self.distortion = np.linalg.cond(D)
        self.ref = {}
        for c in set(guards.values()):
            basis, _ = np.linalg.qr(D[:, [violated(c, x) for x in words]])
            self.ref[c] = self.eye - 2*basis@basis.T

    def support(self, terms):
        terms = list(terms)
        if not terms:
            return 0*self.eye
        val, vec = np.linalg.eigh(sum(terms))
        assert val.min() > -1.e-9
        yes = val > 1.e-9
        if any(yes):
            self.gap = min(self.gap, min(val[yes]))
            assert self.gap >= 1/self.distortion**2 - 1.e-9
        return vec[:, yes] @ vec[:, yes].T

    def meet(self, terms):
        return self.eye-self.support(self.eye-v for v in terms)

    def label(self, d, rules, guards):
        observed = {}
        for i in range(1+max(g for g, _, _, _ in guards)):
            for a in range(2):
                observed[i, a] = self.support(
                    (self.eye-self.ref[c])/2
                    for (g, k, u, _), c in guards.items()
                    if (k == i and u == a) or (g == i and a))
        active = self.support((self.eye-r)/2 for r in self.ref.values())
        pairs = []
        for s in combinations(range(d), 3):
            parts = [[], []]
            for bits in product(range(2), repeat=3):
                projected = self.meet(observed[i, v] for i, v in zip(s, bits))
                c = clause(s, sum(v << i for i, v in zip(s, bits)))
                parts[int(c in rules)].append(projected)
            pair = [self.support(t) for t in parts]
            assert np.linalg.norm(self.support(pair)-active) < 1.e-9
            pairs.append(pair)
        return active, pairs


def copy(pairs, P, lin, kappa):
    """Polar part of the map obtained through a *single* clock inverse."""
    size = len(P)
    eye = np.eye(size)
    shifts = [mv(lin, 1 << i) for i in range(len(pairs))]
    total = size*size
    C = np.eye(total*(len(pairs)+1))
    wrong = np.kron(eye[:, :1], P)
    for j, ((zero, one), h) in enumerate(zip(pairs, shifts)):
        O = one@np.linalg.pinv(zero+one, rcond=1.e-9, hermitian=True)
        assert np.linalg.norm(O@zero)+np.linalg.norm(O@one-one) < 1.e-9
        X = eye[np.arange(size)^h]
        T = np.kron(eye, eye-O)+np.kron(X, O)
        block = slice(total*j, total*(j+1))
        nxt = slice(total*(j+1), total*(j+2))
        C[nxt, block] = -T
        wrong = (np.kron(eye, eye-one)+np.kron(X, one))@wrong
    rhs = np.zeros((len(C), size))
    rhs[:size] = P
    allrows = np.linalg.solve(C, rhs)
    assert np.linalg.norm(C@allrows-rhs) < 1.e-10
    assert np.linalg.norm(allrows, 2) <= (len(pairs)+1)*kappa+1.e-9
    V = allrows[-total:]
    u, s, v = np.linalg.svd(V, full_matrices=False)
    keep = s > 1.e-9
    assert min(s[keep]) >= 1/kappa-1.e-9 and max(s) <= kappa+1.e-9
    U = u[:, keep] @ v[keep]
    assert np.linalg.norm(U.T@U-P) < 1.e-9
    return V, U, np.linalg.norm(V-wrong)


def sweep(d):
    """Skew generators send |b> toward |a> with positive angle."""
    for j in range(1, d):
        bit = 1 << j
        yield [(a, a ^ bit) for a in range(1, 1 << d)
               if a & (bit-1) and not a & bit], pi/4

    def collapse(amplitude):
        v = amplitude[0]
        for i in range(1, d):
            w, u = 1 << i, amplitude[i]
            yield [(w+1, w)], pi/2
            yield [(1, w+1)], atan2(u, v)
            yield [(w+1, w)], -pi/2
            v = sqrt(u*u+v*v)

    yield from collapse([2**(-(k+1)/2) for k in range(d)])
    yield [(1, 3)], pi   # Make the near vector negative, reinforcing the finite overlap.
    for pairs, angle in reversed(list(collapse([1.]*d))):
        yield pairs, -angle


def turn(K, t):
    assert np.linalg.norm(K+K.T)+np.linalg.norm(K@K@K+K) < 2.e-8
    return np.eye(len(K))+sin(t)*K+(1-cos(t))*K@K


def rotate(d, U, beta, expected):
    size = 1 << d
    allbits = np.eye(size)
    final, ideal = allbits.copy(), allbits.copy()
    for pairs, theta in sweep(d):
        K = np.zeros((size, size))
        for a, b in pairs:
            assert (a ^ b).bit_count() == 1 and min(a, b)
            K[a, b], K[b, a] = 1, -1
        Q = (U.T@np.kron(K, allbits)@U)/(-tanh(beta))
        assert np.linalg.norm(Q-expected@K@expected.T) < 2.e-9
        final = turn(Q, theta)@final
        ideal = turn(K, theta)@ideal
    assert np.linalg.norm(final.T@final-allbits) < 2.e-9
    v = sum(allbits[:, 1 << i] for i in range(d))/sqrt(d)
    assert np.linalg.norm(ideal@np.r_[0., np.ones(size-1)]/sqrt(size-1)+v) < 1.e-10
    return final


def inverse_test(body, rows, chart, U):
    size = len(U)
    valid = np.array([body.verified(x) for x in chart])
    assert all(not parity(a & (1+2*x)) for a in rows for x in chart)
    start = np.ones(size)/sqrt(size)
    prepared = U@start
    hit = np.sum(prepared[valid]**2)
    r = Random(77103)
    full = rows+[r.getrandbits(1+body.names) for _ in range(body.q-1-len(rows))]
    tags = [body.field.tag(x, body.t) for x in chart]
    base = r.getrandbits(body.D)
    for z, bit in product(range(2), repeat=2):
        h = bit ^ base
        address = body.history(len(rows), 4, full, h, z)
        for b, trial in enumerate(public_rows(body, None, address)):
            for x, t, v in zip(chart, tags, valid):
                assert verify(body, address, b, trial, body.complete(address, b, [x])) == (
                    v and b == z ^ parity(h & t))
    # Uniform first six mask bits, both polarities, fresh fair fallback.
    masks = np.arange(64)
    signed = np.empty((size, 2, 64, 2))
    for j, t in enumerate(tags):
        ph = (-1.)**np.bitwise_count(masks & (t & 63))
        for z in range(2):
            if valid[j]:
                signed[j, z] = ((-1)**z*ph)[:, None]
            else:
                signed[j, z] = np.array([1., -1.])
    signed[:, 1] *= -1
    post = signed*prepared[:, None, None, None]/sqrt(2)
    back = (U.T@post.reshape(size, -1)).reshape(post.shape)
    assert np.max(abs((back**2).sum(axis=(0, 3))-1)) < 2.e-9
    clean = start @ (back.sum(axis=3)/sqrt(2)).mean(axis=1)
    spectrum = ((-1.)**np.bitwise_count(masks[:, None] & masks))@clean/64
    predicted = np.zeros(64)
    for j in np.flatnonzero(valid):
        predicted[tags[j] & 63] += prepared[j]**2
    assert np.linalg.norm(spectrum-predicted) < 2.e-9
    return hit


def example(G, plant, delta):
    d = 4
    n, size = d+len(G), 1 << d
    rows, rules, guards = source(d, plant, len(G))
    body = HashBody(n, sorted(set(rules+list(guards.values()))))
    assert [x for x in range(1 << n) if body.verified(x)] == [plant]
    c = mv(G, plant) ^ delta
    hash_rows = [((a | (1 << (d+i))) << 1) | ((c >> i) & 1) for i, a in enumerate(G)]
    chart = [y | ((mv(G, y)^c) << d) for y in range(size)]
    beta = log(n)/n
    A = tilted(d, beta)
    D = tilted(d, -beta)
    assert np.linalg.norm(D.T@A-np.eye(size)/np.cosh(beta)**d) < 1.e-11
    gates = Gates(D, chart, guards)
    P, pairs = gates.label(d, rules, guards)
    V, U, wrong = copy(pairs, P, dual(rows, d), exp(d*beta))
    assert wrong > .01
    # Here the checker alone uses plant to predict the mathematical polar map.
    active = [i for i, x in enumerate(chart) if x >> d]
    Z = [i ^ plant for i in active]
    J = D[:, active]
    weights, axes = np.linalg.eigh(J.T@J)
    Y = J@((axes/np.sqrt(weights))@axes.T)
    expected = np.zeros_like(P)
    expected[:, Z] = Y
    labelled = np.zeros((size**2, len(active)))
    for j, z in enumerate(Z):
        labelled[z*size:(z+1)*size, j] = J[:, j]
    assert np.linalg.norm(U-labelled@Y.T) < 1.e-9
    assert np.linalg.norm(V-labelled@np.linalg.pinv(J)) < 1.e-9
    op = rotate(d, U, beta, expected)
    if not delta:
        assert np.linalg.norm(op@A[:, plant]-A[:, plant]) < 1.e-9
    hit = inverse_test(body, hash_rows, chart, op)
    assert (hit == 0.) == (delta != 0)
    print("guards", G, "delta", delta, "W", len(active), "names", body.n,
          "active clauses", len(body.base), "clock", (1+len(rows))*size**2,
          "gap %.6g wrong %.7g hit %.9g" % (gates.gap, wrong, hit))


def limiting_case():
    # Full cube moments which bound the polar distortion of the neighbor
    # vector, even after deleting other labels. No large circuit execution.
    for n in [100, 10**4, 10**6, 10**10, 10**16]:
        d = n//2
        beta = log(n)/n
        tau = tanh(beta/2)
        def moment(k):
            diag = sum(tau**j * c for j, c in
                       {1: [], 2: [(2, 1)], 4: [(2, 6), (4, 1)]}[k])
            a = exp(d*(log1p(diag)-k*log1p(tau*tau)/2))
            return a*(1+(d-1)*tanh(k*beta/2)**2)
        e1 = max(0, moment(2)-2*moment(1)+1)
        e2 = max(0, moment(4)-2*moment(2)+1)
        print("n", n, "sqrt d*tau %.7g control error <= %.7g" %
              (sqrt(d)*tau, sqrt(e1)+sqrt(e2)))
    assert sqrt(e1)+sqrt(e2) < 2.e-6


if __name__ == "__main__":
    example([11, 14, 7, 13], 11, 0)
    example([11, 7], 5, 0)
    example([11, 7], 5, 1)
    limiting_case()
