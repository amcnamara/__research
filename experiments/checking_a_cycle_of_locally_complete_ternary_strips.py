"""Three choices at every interface, no compatible cycle. Check sharp deletion witnesses."""

from functools import cache
from itertools import product
from random import Random

from joining_ternary_strips_across_unpinned_links import read, solve
from retaining_a_matching_of_requested_ternary_colours import pairs, step
from retaining_a_matching_of_requested_ternary_colours import read as old_read
from retaining_a_matching_of_requested_ternary_colours import solve as old_solve
from retaining_one_ternary_reading_while_choosing_another import read_many
from testing_two_prescribed_readings_on_the_original_dense_clauses import (
    Field,
    Selector,
    calls,
    controls,
    fixture,
    force,
    graph,
    joint_check,
    legal,
    packet,
    ports,
    probe,
    score,
)

A = ((2, 2, 1), (2, 0, 0), (2, 1, 0), (2, 0, 1), (0, 1, 1), (1, 2, 2), (0, 1, 0))
B = ((0, 2, 0), (1, 2, 2), (2, 0, 2), (0, 1, 1), (0, 0, 0), (0, 1, 2), (0, 0, 2))


def make(m, L=7):
    assert m >= 2 and m % L == 2 and L >= 7 and L % 2
    k = 2 * m - 1
    n = 2 * m * L
    U = [(2 * i + 1, 2 * i) for i in range(n)]
    D = dict.fromkeys(range(2 * n), 0)
    Q = []
    V = []
    for r in range(m):
        v = [(-1 + (2 * m - 2) * r + 2 * m * j) % n for j in range(L)]
        V.append(v)
        q = [U[(i + k) % n][0] for i in v]
        Q.append(q)
        for i, (u, t, b) in zip(v, template(bool(r), L), strict=True):
            D[U[i - k - 1][1]], D[U[i - 1][1]], D[U[i][0]] = u, t, b
    for r, v in enumerate(V):
        assert all(
            U[i - k][0] == Q[r - 1][(j - (1 if r else 2)) % L] for j, i in enumerate(v)
        )
    J = {e: 0 for q in Q for e in q[2:]}
    return n, k, U, D, Q, V, J


def literal(K, e, t):
    return K[9 * e + 1 + 3 * ((t + 2) % 3)]


def template(normal, L):
    if normal:
        return A + ((1, 2, 0),) * (L - 7)
    return B[:6] + ((1, 0, 2),) * (L - 7) + B[6:]


def sample(m, L, seed):
    n, k, _U, D, Q, _V, J = make(m, L)
    g, h = Q[-1][:2]
    C, K = fixture(n, k, D, g, h, seed)
    e = Q[0][3]
    return (
        C,
        [literal(K, f, 0) for f in J if f != e],
        tuple(literal(K, e, t) for t in range(3)),
    )


def independent():
    rng = Random(1835)
    total = hits = 0
    for m, L in ((1, 3), (2, 3), (2, 4), (3, 2), (4, 3), (3, 5)):
        n = 2 * m * L
        k = 2 * m - 1
        U = [(2 * i + 1, 2 * i) for i in range(n)]
        P = ports(graph(n, k + 1))
        for z in range(60):
            D = {j: rng.randrange(3) for j in range(2 * n)}
            D[0] = (D[0] - sum(D.values())) % 3
            ids = [a for a, _ in U[z % 2 :: 2]]
            g, h = rng.sample(ids, 2)
            S = rng.randrange(3)
            free = rng.sample(ids, rng.randrange(min(5, len(ids))))
            J = {i: rng.randrange(3) for i in ids if i not in free}
            if z % 2 == 0 and len(J.keys() - {g, h}):
                J.pop(g, None)
                J.pop(h, None)
            exp = old_solve(U, k, D, g, h, S, J, [], 5)
            W = solve(U, k, D, g, h, S, J, [], 5)
            assert W is not None and bool(W) == bool(exp)
            if W:
                assert legal(P, D, W) and (W[g] + W[h] + S) % 3 == 0
                assert all(W[j] == t for j, t in J.items())
            hits += bool(W)
            total += 1
    print("whole-list comparisons", total, hits)


IDENTITY = {(x, x) for x in range(3)}
DEC = {(x, (x - 1) % 3) for x in range(3)}


def mul(R, S):
    return {(a, c) for a, b in R for t, c in S if b == t}


@cache
def column(u, v, d, p, q):
    # Independent direct check of all five free trits.
    R = set()
    for x, y, X, Y, b in product(range(3), repeat=5):
        if (x + u + p - X - b) % 3 or (y + v + b + d - Y - q) % 3:
            continue
        if (x + u) % 3 != p and X != b:
            continue
        if (y + v - b - d) % 3 != 0 and Y != q:
            continue
        R.add(((x, y), (X, Y)))
    assert R == {(z, r) for z, T in step(u, v, d, p, q).items() for r, b in T}
    return R


@cache
def relation(L, normal, total=0, before=None, after=None):
    # Incoming pair is shifted one column on a normal strip and two on the other.
    s = 1 if normal else 2
    table = set()
    for a, b in pairs:
        p = [0] * L
        q = [0] * L
        if before:
            p[before[0]] = before[1]
        if after:
            q[after[0]] = after[1]
        p[:2] = [a, (total - sum(p) - a) % 3]
        q[:2] = [b, (total - sum(q) - b) % 3]
        live = {(x, x) for x in pairs}
        for i, row in enumerate(template(normal, L)):
            live = mul(live, column(*row, p[(i - s) % L], q[i]))
        if any(x == y for x, y in live):
            table.add((a, b))
    return table


def change(kind, j):
    # kind is the first strip, an intermediate one, or the last one.
    if kind == 0:
        return 2 if j in (3, 5) else 1
    if kind == 1:
        return 2 if j == 2 else 1
    return 1


def minimal():
    for row in ((1, 2, 0), (1, 0, 2)):
        M = column(*row, 0, 0)
        MM = mul(M, M)
        assert mul(MM, MM) == MM
    count = 0
    for L in range(7, 22, 2):
        assert relation(L, True) == IDENTITY
        assert relation(L, False) == DEC
        assert (2, 2) in relation(L, True, 1)
        # On zero total, trit one at the special mark still cannot close.
        for val in (1, 2):
            pair = (3, val)
            product2 = mul(
                relation(L, False, 0, after=pair), relation(L, True, 0, before=pair)
            )
            assert bool(product2 & IDENTITY) == (val == 2)
        for j in range(2, L):
            for kind in range(3):
                pair = (j, change(kind, j))
                total = int(kind == 2)
                R = mul(
                    relation(L, kind != 0, total, after=pair),
                    relation(L, kind != 2, total, before=pair),
                )
                if kind == 2:
                    assert (2, 2) in R
                else:
                    assert (mul(R, DEC) if kind == 1 else R) & IDENTITY
                count += 1
    print("two idempotent squares, deletion calculations", count, flush=True)


def deletions(m, L):
    n, k, U, D, Q, _V, J = make(m, L)
    g, h = Q[-1][:2]
    P = ports(graph(n, k + 1))
    assert solve(U, k, D, g, h, 0, J, []) is False
    for r in range(m):
        kind = 0 if r == 0 else 2 if r == m - 1 else 1
        for j in range(2, L):
            e = Q[r][j]
            H = J | {e: change(kind, j)}
            W = solve(U, k, D, g, h, 0, H, [])
            assert W and legal(P, D, W) and all(W[x] == y for x, y in H.items())
            assert (W[g] + W[h]) % 3 == 0
    print("repairs", m, L, len(J), flush=True)


def signs(m, L, seed, markers):
    C, H, G = sample(m, L, seed)
    assert len(C) == 180 * m * L
    assert len(H) == m * (L - 2) - 1
    for t, x in enumerate(G):
        J = H + [x]
        W = read(C, J, log := [])
        assert log and log[-1] == ("strips", 2 * m - 1, m, L, 2 * m - 2, 2)
        if m == 2:
            assert old_read(C, J) is None
            old = old_read(C, J, cap=2)
            assert old is not None and bool(old) == (t == 2)
            assert read_many(C, J) is None
        if t != 2:
            assert W is False
            continue
        D, X = joint_check(C, J, W)
        parent = C
        for value in H:
            parent = force(parent, value)
        assert [score(force(parent, key), X) for key in G] == [1, 1, 0]
        if m == 2:
            for j in range(len(H) + 1):
                obs = H + [G[0]]
                del obs[j]
                joint_check(C, obs, read(C, obs, cap=3))
            R = Selector(X, D, seed - 37)
            b = 2 * len(X)
            assert R.variables[b : b + 2] == bytes((38 - seed, seed - 37))
            probe(Field(R.Q), R)
            markers.append(R.variables[b + 1])
    print("signed", m, L, len(C), len(H), G, log, flush=True)


if __name__ == "__main__":
    independent()
    minimal()
    markers = []
    for m, L in ((2, 7), (9, 7), (11, 9), (17, 15)):
        deletions(m, L)
        for seed in (37, 38):
            signs(m, L, seed, markers)
    controls()
    calls(packet(), markers)
