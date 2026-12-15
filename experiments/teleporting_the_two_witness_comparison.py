"""Check the equality converse on actual paths and small public circuits.

All matrix tests use finite precision. The probability estimates and the
computational implication are proved separately in the working record.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import sqrt

import numpy as np
from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    public_rows,
    verify,
)
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity

eps = 3e-10
rng = np.random.default_rng(1846)


def adj(a):
    return a.conj().T


def check(x, y):
    assert np.max(np.abs(x - y)) < eps


def bottom(a):
    check(a, adj(a))
    return np.linalg.eigvalsh(a)[0]


def expect(rho, effect):
    t = np.einsum("ij,ji->", rho, effect)
    assert abs(t.imag) < eps
    return t.real


def matrix(r, c):
    return rng.standard_normal((r, c)) + 1j * rng.standard_normal((r, c))


def unitary(n):
    return np.linalg.qr(matrix(n, n))[0]


def vector(v):
    return np.outer(v, v.conj())


def bell(m):
    return np.eye(m).reshape(-1) / sqrt(m)


def basis(m):
    for i, j in product(range(m), repeat=2):
        yield np.roll(np.diag(np.exp(2j * np.pi * i * np.arange(m) / m)), j, axis=0)


def frame(m, n):
    # Horn et al., Theorem 6. Move the second sender into Bob's lab.
    if n < m * m:
        return list(basis(m))[:n]
    i, j = np.indices((m, m))
    fourier = np.exp(2j * np.pi * i * j / m) / sqrt(m)
    return [fourier * np.exp(2j * np.pi * (i + m * j) * t / n) for t in range(n)]


def prob(P):
    n = len(P)
    s, b = np.trace(P) / n, P.mean()
    p = 0.5 + n * (s - b) / (2 * (n - 1))
    check(
        p,
        np.mean(
            [
                (P[i, i] + P[j, j] + 2 - P[i, j] - P[j, i]) / 4
                for i, j in combinations(range(n), 2)
            ]
        ),
    )
    return s, b, p


def root(a):
    eig, u = np.linalg.eigh(a)
    assert min(eig) > -eps
    return (u * np.sqrt(eig.clip(min=0))) @ adj(u)


def path(left, right, state, P, m, back):
    """Compare Bob's actual observable to the local path effects."""
    n, dim = len(left), len(left[0])
    D = m * m
    one = np.eye(dim)
    X = np.kron(np.mean(left, axis=0), one)
    Y = np.kron(one, np.mean(right, axis=0))
    L = np.mean([np.kron(a, b) for a, b in zip(left, right, strict=True)], axis=0)
    check(expect(state, X), back**2 / D)
    for i, j in product(range(n), repeat=2):
        check(expect(state, np.kron(left[i], right[j])), P[i, j] / D)
    Z = root(X @ Y)
    assert min(map(bottom, (X - L, Y - L, Z - L))) > -eps
    s, b, p = prob(P)
    c = s / D
    check(expect(state, L), c)
    check(expect(state, X @ Y), b / D)
    for T in (X, Y):
        assert c**3 * (expect(state, T) - c) <= 4 * (b / D - c * c) + eps
    k = (back * back - 1) / (4 * D**3)
    assert b + eps >= s * s / D + k * s**3
    assert p <= 1 - (n - D) / (2 * D * (n - 1)) - n * k / (2 * (n - 1)) + eps
    return expect(state, Y)


def extract(E, rho, m):
    """Build Bob's channel and score a Bell test, without sending M."""
    r = len(E) // m
    K = m * np.trace(E.reshape(m, r, m, r), axis1=0, axis2=2)
    G = np.kron(np.eye(m), 2 * np.linalg.inv(np.eye(r) + K))
    J = G @ E @ G
    assert bottom(J - 2 * E + np.kron(np.eye(m), K)) >= -eps
    missing = np.eye(r) / m - np.trace(J.reshape(m, r, m, r), axis1=0, axis2=2)
    assert bottom(missing) > -eps
    J += np.kron(np.eye(m) / m, missing)
    # J=(id tensor dual channel)(Bell). Reconstruct every Kraus matrix.
    w, V = np.linalg.eigh(m * J)
    ks = [sqrt(max(0, t)) * v.reshape(m, r).conj() for t, v in zip(w, V.T, strict=True)]
    check(sum(adj(k) @ k for k in ks), np.eye(r))
    out = sum(u @ rho @ adj(u) for u in (np.kron(np.eye(m), k) for k in ks))
    f = expect(out, vector(bell(m)))
    check(f, expect(rho, J))
    return f


def forward(m, n, noise):
    """Input shared on A,B. Alice's half becomes the hypothetical message."""
    prior = (1 - noise) * vector(bell(m)) + noise * np.eye(m * m) / (m * m)
    un = frame(m, n)
    for u in un:
        check(u @ adj(u), np.eye(m))
    up = [np.kron(u, np.eye(m)) for u in un]
    sigma = [u @ prior @ adj(u) for u in up]
    effects = [vector(u @ bell(m)) for u in up]
    if noise:
        effects = [0.99 * e + 0.01 * vector(unitary(m * m)[:, 0]) for e in effects]
    P = np.array([[expect(st, e) for e in effects] for st in sigma])
    s, b, p = prob(P)
    D = m * m
    if noise == 0:
        check(p, min(1, 1 - (n - D) / (2 * D * (n - 1))))
    state = np.kron(prior, vector(bell(m))).reshape([m] * 8)
    state = state.transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(D * D, D * D)
    swap = np.eye(D).reshape([m] * 4).transpose(1, 0, 2, 3).reshape(D, D)
    y = sum(expect(np.eye(D) / D, e) for e in effects) / n
    for w in basis(m):
        outcome = vector(np.kron(np.eye(m), w) @ bell(m))
        correct = swap @ np.kron(np.eye(m), w.T)
        local = path(
            [adj(u) @ outcome @ u for u in up],
            [adj(correct) @ e @ correct for e in effects],
            state,
            P,
            m,
            1,
        )
        check(y, local)
    f = sum(extract(e, st, m) for e, st in zip(effects, sigma, strict=True)) / n
    assert f + eps >= 2 * s - D * y
    assert 2 * s - D * y + eps >= s - 4 * D**3 * max(0, b - s * s / D) / s**3
    print(
        "forward",
        m,
        n,
        noise,
        "pair success",
        round(p, 9),
        "Bell fraction",
        round(f, 9),
    )
    return P


def interaction(n, r):
    # Bob sends one qubit. Alice coherently operates on it and returns it.
    m = 2
    I = np.eye(r)
    psi = matrix(r, r)
    psi /= np.linalg.norm(psi)
    B = [unitary(r * m)[:, :r] for _ in range(n)]
    A = [unitary(r * m) for _ in range(n)]

    def result(i, j):
        v = psi @ B[j].T
        # A, B', M -> A, M, B' -> A, B', M
        z = A[i] @ v.reshape(r, r, m).transpose(0, 2, 1).reshape(r * m, r)
        y = z.reshape(r, m, r).transpose(0, 2, 1).reshape(r, r * m)
        return y.T @ y.conj()

    obs = []
    for i in range(n):
        e, u = np.linalg.eigh(result(i, i))
        obs.append(u[:, e > 1e-9] @ adj(u[:, e > 1e-9]))
    P = np.array([[expect(result(i, j), obs[j]) for j in range(n)] for i in range(n)])
    check(np.diag(P), 1)
    state = vector(np.kron(psi, np.eye(4) / 2))
    outcomes = [
        (w.T, (np.kron(np.eye(2), w) @ bell(m)).conj().reshape(2, 2)) for w in basis(m)
    ]
    for (u, t), (v, l) in product(outcomes, repeat=2):
        left, right = [], []
        for i in range(n):
            # Alice's incoming Bell half is first. Her second is fresh.
            k = np.kron(I, l.reshape(1, 4)) @ np.kron(A[i] @ np.kron(I, u), np.eye(2))
            left.append(adj(k) @ k)
            # Contract Bob's sent message against his first Bell half.
            k = np.kron(np.kron(I, t.reshape(1, 4)) @ np.kron(B[i], np.eye(2)), v)
            right.append(adj(k) @ obs[i] @ k)
        path(left, right, state, P, 4, 2)
    s, b, p = prob(P)
    print("feedback", r, n, "all 16 paths", round(s, 9), round(b, 9), round(p, 9))


FORMS = (1, 2, 4, 3, 5, 6)
NAMES = 13
seeds = (1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1)


def lit(v, bit):
    return v if bit else -v


def positive(tag):
    f = [parity(x & tag) for x in FORMS]
    return sum(
        (v << i) for i, v in enumerate(f + [seeds[2 * i + b] for i, b in enumerate(f)])
    )


def absent(a, b):
    pivot = (a ^ b) & -(a ^ b)
    return tuple(
        2 * i + 1 - parity(a & f)
        for i, f in enumerate(FORMS)
        if not parity(f & (a ^ b)) and (f.bit_count() == 1 or f & pivot)
    )


@lru_cache(None)
def circuit(neg):
    # Six forms. One shared bit per form, forced by the selected slot.
    rows = []
    for a, b in product((-1, 1), repeat=2):
        rows.append((-NAMES, a, 2 * b))
    for j, x in enumerate(FORMS[3:], 4):
        v, w = (i + 1 for i in range(3) if x >> i & 1)
        for a, b in product(range(2), repeat=2):
            rows.append((-lit(v, a), -lit(w, b), lit(j, a ^ b)))
    for i, value in enumerate(seeds):
        guard = lit(1 + i // 2, i % 2)
        x = lit(7 + i // 2, value)
        rows += [(-guard, x, NAMES), (-guard, -x if i in neg else x, NAMES)]
    return tuple(rows)


def score(rows, x):
    return all(any(((x >> (abs(a) - 1)) & 1) == (a > 0) for a in row) for row in rows)


@lru_cache(None)
def survivors(neg):
    rows = circuit(neg)
    # Independent enumeration, including the shared and unused bits.
    return frozenset(z for z in range(1 << NAMES) if score(rows, z))


def hybrid(P):
    population = survivors(())
    assert population == {positive(z) for z in range(8)}
    pairs = list(combinations(range(8), 2))
    total = np.zeros(3)
    signed = 0
    focus = None
    for a, b in pairs:
        slots = absent(a, b)
        assert len(slots) == 2
        target = {positive(a), positive(b)}
        vals = []
        for i in range(3):
            neg = slots[:i]
            remain = survivors(neg)
            assert target <= remain and len(remain) == (8 >> i)
            # A finite enumerating protocol tests for population two.
            # Then the two satisfying words can be sent with orthogonal names.
            hit = (
                1
                if len(remain) == 2
                else (P[a, a] + P[b, b] + 2 - P[a, b] - P[b, a]) / 4
            )
            vals.append(hit)
            for t in (a, b):
                assert all(
                    2 * j + parity(t & f) not in neg for j, f in enumerate(FORMS)
                )
        total += vals
        # In challenge k the unique bit w satisfies u*w=b in the
        # positive instance. The opposite bit kills the entire slot.
        for i, c in enumerate(slots):
            w = seeds[c]
            for mask in (0, 1):

                def test(
                    bit, slots=slots, i=i, c=c, mask=mask, w=w, target=target, vals=vals
                ):
                    trial = slots[:i] + ((c,) if bit != mask * w else ())
                    live = survivors(trial)
                    assert target <= live
                    return 1 if len(live) == 2 else vals[0]

                B = test(1) - test(0)
                # Draw b uniformly and use (2b-1)(2*success-1).
                check(B, sum((2 * q - 1) * (2 * test(q) - 1) for q in (0, 1)) / 2)
                check(B * (-1) ** (mask * w), vals[i + 1] - vals[i])
                signed += 1
        if focus is None and vals[0] < 0.99:
            focus = (slots, target)
    check(total / len(pairs), [13 / 14, 13 / 14, 1])
    print(
        "all distinct pairs",
        len(pairs),
        "signed expectations",
        signed,
        "scores",
        [str(Fraction(float(x)).limit_denominator(100)) for x in total / len(pairs)],
    )
    return focus


def physical(slots, region):
    # At unchanged history each designated full word is independent of
    # the unused source. The public clauses and their active rows do change.
    last = None
    checks = 0
    layouts = set()
    for i in range(3):
        neg = slots[:i]
        body = HashBody(NAMES, circuit(neg))
        current = []
        for z in (0, 1):
            h = body.history(0, 0, [0] * (body.q - 1), 0, z)
            rows = public_rows(body, None, h)
            if not z:
                layouts.add(rows[0])
            for x, answer in product(
                sorted(region) + [min(survivors(()) - region)], (0, 1)
            ):
                completed = body.complete(h, answer, [x])
                ok = verify(body, h, answer, rows[answer], completed)
                assert ok == (answer == z and x in survivors(neg))
                if x in region and ok:
                    current.append(completed)
                checks += 1
        if last is not None:
            assert last == current
        last = current
        print("public", i, "names", body.n, "active", len(rows[0]) - body.mark)
    assert len(layouts) == 3
    print("public marked tests", checks, "unchanged", len(last))


def controls():
    # Squaring the matrix comparison would give a false inequality.
    a = vector(np.array([1, 0]))
    b = vector(np.array([1, 1]) / sqrt(2))
    L = (np.kron(a, a) + np.kron(b, b)) / 2
    prod = np.kron((a + b) / 2, (a + b) / 2)
    margin = bottom(prod - L @ L)
    assert margin < -0.02 and bottom(root(prod) - L) > -eps
    print("squared operator claim", round(margin, 9))
    # Bob alone has no information about the equality coin.
    response = np.arange(8) / 8
    check(prob(np.tile(response, (8, 1)))[2], 0.5)
    # Uniform binary matrices, allowing collisions and zero rows.
    for w in (1, 2):
        for i, j in combinations(range(8), 2):
            same = sum(
                all(not parity(x & (i ^ j)) for x in M)
                for M in product(range(8), repeat=w)
            )
            assert same * 2**w == 8**w


if __name__ == "__main__":
    controls()
    initial = forward(2, 8, 0)
    for args in ((2, 5, 0), (2, 11, 0.006), (3, 10, 0.01), (3, 18, 0), (4, 17, 0)):
        forward(*args)
    interaction(19, 2)
    interaction(17, 3)
    physical(*hybrid(initial))
