"""Test a repeated identity matrix inside the original signed ternary choices."""

from itertools import product
from random import Random

from checking_a_cycle_of_locally_complete_ternary_strips import column, literal, mul
from joining_ternary_strips_across_unpinned_links import read as orders
from joining_ternary_strips_across_unpinned_links import solve as earlier
from propagating_the_ordered_states_of_a_ternary_strip import decide as previous
from reading_separate_ternary_choices_across_multiple_strips import read, solve
from retaining_a_matching_of_requested_ternary_colours import pairs
from retaining_a_matching_of_requested_ternary_colours import read as acquire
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

COPY = ((2, 0, 0), (2, 1, 1), (2, 0, 1))
FIX = ((1, 1, 1), (2, 0, 0), (0, 0, 0), (1, 2, 1))


def instance(bits, m):
    L = 7 * bits
    assert m >= 3 and (L + 1) % m == 0
    stride = (L + 1) // m
    k = 2 * m * stride - 1
    n = 2 * m * L
    U = [(2 * i + 1, 2 * i) for i in range(n)]
    d = dict.fromkeys(range(2 * n), 0)
    Q = []
    V = []
    for r in range(m):
        v = [(-1 + (k - 1) * r + (k + 1) * j) % n for j in range(L)]
        V.append(v)
        q = [U[(i + k) % n][0] for i in v]
        Q.append(q)
        for i, (u, t, b) in zip(v, (COPY + FIX) * bits, strict=True):
            d[U[i - k - 1][1]], d[U[i - 1][1]], d[U[i][0]] = u, t, b
    for r, v in enumerate(V):
        assert all(U[i - k][0] == Q[r - 1][j - 1] for j, i in enumerate(v))
    J = {e: 0 for q in Q for j, e in enumerate(q) if j % 7 > 1}
    return n, k, U, d, Q, J


def sample(bits, m, seed):
    n, k, _U, d, Q, J = instance(bits, m)
    g, h = Q[0][:2]
    C, K = fixture(n, k, d, g, h, seed)
    return (
        C,
        tuple(literal(K, e, 0) for e in J),
        [[tuple(literal(K, e, i) for i in range(3)) for e in q] for q in Q],
    )


ZERO = ((0, 0), (1, 2), (2, 1))
SEVEN = tuple(x for x in pairs if x not in ((1, 0), (1, 1)))


def states(bits):
    return product(ZERO, *([SEVEN] * (bits - 1)))


def blocks():
    def run(U, x=(0, 0), y=(0, 0)):
        P = {(a, a) for a in pairs}
        for i, r in enumerate(U):
            p = x[i - 1] if i in (1, 2) else 0
            q = y[i] if i < 2 else 0
            P = mul(P, column(*r, p, q))
        return P

    gate = run(FIX)
    assert gate == {((1, 1), (1, 1))}
    transfer = {(x, y) for x in pairs for y in pairs if gate & run(COPY, x, y)}
    assert mul(transfer, transfer) == transfer
    assert {x for x, y in transfer if x == y} == set(SEVEN)
    assert len(transfer) == 13
    assert {x for x, y in transfer if (y, x) in transfer} == set(SEVEN)
    assert all(x == y for x, y in transfer if (y, x) in transfer)
    for b in range(1, 6):
        counts = [0] * 3
        for options in states(b):
            counts[sum(sum(x) for x in options) % 3] += 1
        assert counts == [7 ** (b - 1) + a for a in (2, -1, -1)]
        print("ordered choices", b, counts, flush=True)


def named(edges, data):
    return {edges[7 * j + i]: t for j, w in enumerate(data) for i, t in enumerate(w)}


def decide(n, k, U, d, Q, H):
    g, h = Q[0][:2]
    X = solve(U, k, d, g, h, 0, H, [])
    assert X is not None
    if X:
        assert legal(ports(graph(n, k + 1)), d, X)
        for q in Q:
            for j in range(0, len(q), 7):
                assert (X[q[j]], X[q[j + 1]]) == (X[Q[0][j]], X[Q[0][j + 1]])
    return bool(X)


def direct():
    n, k, U, d, Q, J = instance(2, 3)
    count = 0
    for a in product(pairs, repeat=2):
        H = J | named(Q[1], a)
        assert decide(n, k, U, d, Q, H) == (a[0] in ZERO and a[1] in SEVEN)
    for a, b in product(states(2), repeat=2):
        H = J | named(Q[1], a) | named(Q[-1], b)
        assert decide(n, k, U, d, Q, H) == (a == b)
        count += 1
    print("81 prefix choices, equality matrix", count, flush=True)
    # The earlier solver enumerates the whole boundary. Grant it all four positions here.
    rng = Random(1840)
    good = 0
    g, h = Q[0][:2]
    for _ in range(120):
        H = dict(J)
        for q in Q:
            for e in q:
                if e not in J and rng.randrange(3) == 0:
                    H[e] = rng.randrange(3)
        X = earlier(U, k, d, g, h, 0, H, [], 4)
        assert X is not None and decide(n, k, U, d, Q, H) == bool(X)
        good += bool(X)
    print("whole-boundary comparisons", 120, good, flush=True)


def address(P, data):
    return tuple(
        P[1][7 * j + i][a] for j, w in enumerate(data) for i, a in enumerate(w)
    )


def joint(C, F, G, W, t):
    # Exactly the four clauses per request used by force, appended in one pass.
    assert not score(C, W)
    start = len(W) + 1
    D = tuple(C) + tuple(
        (e, a * (start + 2 * j), b * (start + 2 * j + 1))
        for j, e in enumerate(F)
        for a, b in product((-1, 1), repeat=2)
    )
    X = W | {i: 0 for i in range(start, start + 2 * len(F) + 2)}
    assert [score(force(D, y), X) for y in G] == [int(u != t) for u in range(3)]
    return force(D, G[t]), X


def small(seed, markers):
    C, H, P = sample(2, 3, seed)
    seen = set()
    for j, x in enumerate(states(2)):
        F = H + address(P, x)
        locus = j % 2
        a = (j // 2) % 2
        t = x[locus][a]
        G = P[-1][7 * locus + a]
        seen.add((locus, a, t))
        for i, e in enumerate(G):
            Q = F + (e,)
            W = read(C, Q)
            if not j:
                assert orders(C, Q) is None and acquire(C, Q, backend=previous) is None
            if t != i:
                assert W is False
                continue
            D, X = joint(C, F, G, W, t)
            if not j:
                E, Y = joint_check(C, Q, W)
                assert D == E and X == Y
                M = Selector(X, D, seed - 37)
                k = 2 * len(X)
                assert M.variables[k : k + 2] == bytes((38 - seed, seed - 37))
                probe(Field(M.Q), M)
                markers.append(M.variables[k + 1])
    print("all two-digit prefixes", len(C), seed, 21, len(seen), flush=True)


def signs(bits, m, seed):
    C, H, P = sample(bits, m, seed)
    data = tuple(ZERO[i % 3] for i in range(bits))
    F = H + address(P, data)
    G = P[-1][7 * (bits - 1)]
    t = data[-1][0]
    log = []
    for i, e in enumerate(G):
        W = read(C, F + (e,), log)
        if t == i:
            assert W
            joint(C, F, G, W, t)
        else:
            assert W is False
    print("signed", bits, m, len(C), len(F), seed, G, G[t], log, flush=True)


if __name__ == "__main__":
    blocks()
    direct()
    markers = []
    for s in (37, 38):
        small(s, markers)
        for b, m in ((2, 3), (3, 11), (4, 29)):
            signs(b, m, s)
    controls()
    calls(packet(), markers)
