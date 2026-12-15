from itertools import product

from checking_the_last_colour_of_a_ternary_matching import (
    fixture,
    joint_check,
    sample,
)
from propagating_the_ordered_states_of_a_ternary_strip import copies, read
from reading_two_sections_of_one_ternary_strip_together import run
from retaining_a_matching_of_requested_ternary_colours import (
    pairs,
    solve,
    trits,
)
from retaining_a_matching_of_requested_ternary_colours import read as old


def distributed(m, D, t):
    B = m * D - (5 * m - 1) // 8
    assert (5 * m - 1) % 8 == 0 and B % 2 and D % 3 == B % 3 == 0 and 3 <= D < B
    n = 16 * B
    k = 2 * m - 1
    U = [(2 * i + 1, 2 * i) for i in range(n)]
    cols = [(1 + 2 * m * j) % n for j in range(n // 2)]
    top = [(x + k) % n for x in cols]
    Q = [U[t][0] for t in top]
    d = dict.fromkeys(range(2 * n), 0)
    for j, x in enumerate(cols):
        a = t if j // 8 % 3 != 1 else 0
        M = [
            (0, 1, 2),
            (2, 2, 1),
            (0, 1, 2),
            (1, 0, 0),
            ((1 + a) % 3, (2 - a) % 3, 0),
            (0, 0, 0),
            (0, 0, 0),
            (1, 2, 0),
        ]
        u, v, w = M[j % 8]
        d[U[cols[j - 1]][1]] = u
        d[U[top[j - 1]][1]] = v
        d[U[x][0]] = w
    assert len(set(cols)) == n // 2 and sum(d.values()) % 3 == 0
    assert all(U[(x - k) % n][0] == Q[j - (8 * D - 3)] for j, x in enumerate(cols))
    return n, k, U, Q, d


def issued(m, D, t, seed):
    n, k, _U, Q, d = distributed(m, D, t)
    g, h = Q[11], Q[19]
    C, K = fixture(n, k, d, g, h, seed)
    H = [K[9 * e + 7] for j, e in enumerate(Q) if j % 8 != 3]
    return C, H, [K[9 * Q[3] + 1 + 3 * ((a + 2) % 3)] for a in trits]


from math import gcd
from random import Random

import numpy as np
from checking_the_last_colour_of_a_ternary_matching import (
    Field,
    Selector,
    calls,
    controls,
    graph,
    legal,
    packet,
    ports,
    probe,
)
from detecting_both_minimal_forbidden_ternary_lists import read as zero_only


def exact():
    # Enumerate the internal trit independently of the solver.
    mats = {}

    def valid(x, y, z, w):
        return (x + y - z - w) % 3 == 0 and (x == y or z == w)

    for u, v, d, p, q in product(trits, repeat=5):
        mats[u, v, d, p, q] = np.array(
            [
                [
                    any(
                        valid((x + u) % 3, p, X, b)
                        and valid((y + v) % 3, (b + d) % 3, Y, q)
                        for b in trits
                    )
                    for X, Y in pairs
                ]
                for x, y in pairs
            ]
        )
    M0 = (1, 2, 0)
    Z = (0, 0, 0)
    M = mats[*M0, 0, 0]
    H = np.kron(M, M)
    A = np.logical_or.reduce([np.kron(mats[*M0, 0, x], mats[*M0, x, 0]) for x in trits])
    R = A @ H @ H

    def power(R, n):
        return np.linalg.matrix_power(R, n)

    assert (power(M, 4) == power(M, 2)).all()
    assert (power(R, 7) == power(R, 5)).all()
    assert power(R, 5).sum() == power(R, 6).sum() == 415
    for r in (5, 6):
        live = []
        for t, z in product(trits, repeat=2):
            D = 28
            T = 79
            s = T + D
            L = T * 2
            q = {5: z, 6: -z % 3, 10: t, 12: 2}
            if t == 0:
                q[14] = 2

            def path(i, j, q=q, T=T, s=s, L=L):
                result = np.eye(9, dtype=bool)
                for b in range(i, j):
                    op = {0: Z, 1: Z, T: (0, 0, 2), T + 1: (0, 0, 1)}.get(b, M0)
                    result = result @ mats[*op, q.get((b - s) % L, 0), q.get(b, 0)]
                return result

            if r == 5 and z == 0 and t in (0, 2):
                assert path(0, L).trace()
            q.pop(14, None)
            begin = np.kron(path(0, 14), path(s, s + 14))
            end = np.kron(path(14 + 3 * r, s), path(s + 14 + 3 * r, L))
            full = begin @ power(R, r) @ end
            if any(full[9 * i + j, 9 * j + i] for i, j in product(range(9), repeat=2)):
                live.append((t, z))
        assert live == [(0, 0), (2, 0)]
        print("paired matrices", r, 415, live)
    # The four-column groups used with scattered holes.
    I = [0, 5, 7]
    for p, q in product(trits, repeat=2):
        F = (
            mats[0, 1, 2, p, 0]
            @ mats[2, 2, 1, 0, 0]
            @ mats[0, 1, 2, 0, 0]
            @ mats[1, 0, 0, 0, q]
        )
        assert np.argwhere(F[np.ix_(I, I)]).tolist() == (
            [[p, -p % 3]] if p == q else []
        )
    for a in trits:
        G = mats[(1 + a) % 3, (2 - a) % 3, 0, 0, 0] @ power(mats[*Z, 0, 0], 2) @ M
        assert np.argwhere(G).tolist() == [[I[i], I[(i + a) % 3]] for i in trits]
    print("three partial bijections and all nine p,q tables")


def tiny():
    rng = Random(1834)
    checks = [0, 0, 0]
    for n, k in ((10, 3), (14, 5), (16, 5), (24, 9), (32, 13), (42, 3)):
        U = [(2 * i + 1, 2 * i) for i in range(n)]
        assert gcd(n, k + 1) == 2
        Q = [U[(1 + k + j * (k + 1)) % n][0] for j in range(n // 2)]
        P = ports(graph(n, k + 1))
        for j in range(45):
            d = {e: rng.randrange(3) for e in range(2 * n)}
            d[0] = (d[0] - sum(d.values())) % 3
            S = rng.randrange(3)
            J = {e: rng.randrange(3) for e in Q}
            g, h = rng.sample(Q, 2)
            openings = rng.randint(0, min(4, len(Q) - 2))
            start = rng.randrange(len(Q))
            for e in (Q[(start + i) % len(Q)] for i in range(openings)):
                J.pop(e)
            if j % 3:
                J.pop(g, None)
            if j % 2:
                J.pop(h, None)
            if not J:
                J[Q[0]] = 1
            W = run(U, k, d, g, h, S, J, [])
            Y = solve(U, k, d, g, h, S, J, [], 4)
            assert Y is not None
            if W is None:
                checks[2] += 1
                continue
            assert bool(Y) == bool(W)
            if W:
                assert (
                    legal(P, d, W)
                    and (S + W[g] + W[h]) % 3 == 0
                    and all(W[e] == v for e, v in J.items())
                )
            checks[int(bool(W))] += 1
    print("direct capped comparison, no yes outside", checks, flush=True)


def parallel_tests():
    for m, r in ((3, 26), (5, 28), (7, 30)):
        T = m * r + 1
        for seed in (37, 38):
            C, J = sample(m, seed, r)
            for H, expected in (
                (range(T - r + 1, T - 3), [2]),
                (range(14, 14 + 3 * ((T - r - 16) // 3), 3), [0, 2]),
            ):
                fixed = [
                    v[2 if j == 12 else 0]
                    for j, v in enumerate(J)
                    if j not in {5, 6, 10} and j not in H
                ]
                for t in trits:
                    A = fixed + [J[10][t]]
                    if m == 3 and t == 2:
                        assert old(C, A, cap=8) is None and zero_only(C, A) is None
                    W = read(C, A, L := [])
                    assert (
                        L
                        and L[0][0] == "paired"
                        and W is not None
                        and bool(W) == (t in expected)
                    )
                    if W:
                        joint_check(C, A, W)
                print(
                    "run",
                    m,
                    r,
                    seed,
                    len(C),
                    len(fixed),
                    J[10],
                    len(H),
                    L,
                    expected,
                    flush=True,
                )


def scattered():
    last = []
    for seed in (37, 38):
        previous = None
        for t in trits:
            C, H, G = issued(5, 6, t, seed)
            if previous:
                assert previous == (H, G)
            previous = H, G
            if t == 1:
                assert (
                    old(C, H + [G[t]], cap=8) is None
                    and zero_only(C, H + [G[t]]) is None
                )
                W = read(C, H, L := [])
                assert W and L[0][0] == "ordered" and W[abs(G[t])] == (G[t] > 0)
                joint_check(C, H, W)
            for x in trits:
                J = H + [G[x]]
                W = read(C, J, L := [])
                assert (
                    L and L[0][0] == "ordered" and W is not None and bool(W) == (x == t)
                )
                if W:
                    F, X = joint_check(C, J, W)
                    if t == 1:
                        B = Selector(X, F, seed - 37)
                        u = 2 * len(X)
                        assert B.variables[u : u + 2] == bytes((38 - seed, seed - 37))
                        probe(Field(B.Q), B)
                        last.append(B.variables[u + 1])
            print("scattered", seed, len(C), len(H), G, t, L, flush=True)
    return last


def wide():
    for u in (0, 1, 2, 3):
        m = 48 * u + 5
        D = 6 * u + 6
        for t in trits:
            n, k, U, Q, d = distributed(m, D, t)
            B = n // 16
            P = {e: 0 for j, e in enumerate(Q) if j % 8 != 3}
            g, h = Q[11], Q[19]
            assert run(U, k, d, g, h, 0, P, []) is None
            Y = copies(U, k, d, g, h, 0, P, [])
            assert Y and all(
                Y[Q[8 * i + 3]] == (t if i % 3 == 0 else 0) for i in range(B)
            )
            for x in trits:
                Z = copies(U, k, d, g, h, 0, P | {Q[3]: x}, [])
                assert Z is not None and bool(Z) == (x == t)
        print("width", n, k, B, D, flush=True)


if __name__ == "__main__":
    exact()
    tiny()
    parallel_tests()
    last = scattered()
    wide()
    controls()
    calls(packet(), last)
