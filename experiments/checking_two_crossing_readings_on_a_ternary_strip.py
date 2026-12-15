from itertools import product
from random import Random

from checking_the_last_colour_of_a_ternary_matching import (
    Field,
    Selector,
    calls,
    controls,
    fixture,
    joint_check,
    packet,
    probe,
)
from propagating_the_ordered_states_of_a_ternary_strip import read as prior
from reading_a_ternary_strip_through_horizontal_bridges import read, solve
from reading_separate_ternary_choices_across_multiple_strips import read as separate
from retaining_a_matching_of_requested_ternary_colours import read as old
from retaining_a_matching_of_requested_ternary_colours import solve as exhaustive
from retaining_a_matching_of_requested_ternary_colours import (
    step,
)

U0 = [0, 0, 0, 1]
E0 = [0, 0, 3, 0]
G0 = [0, 0, 10, 3]
L0 = [0, 2, 21, 6]
L1 = [0, 0, 2, 7]
R = [13, 18, 0, 16]


def design(b=1, span=12):
    assert span == 24 or (span == 12 and b == 1)
    k = span * b + 1
    n = 6 * k
    L = n // 2
    U = [(2 * i + 1, 2 * i) for i in range(n)]
    cols = [(1 + (k + 1) * j) % n for j in range(L)]
    top = [(x + k) % n for x in cols]
    Q = [U[t][0] for t in top]
    d = dict.fromkeys(range(2 * n), 0)
    implicit = set()
    offsets = R * (L // 4) + [13] * 3
    offsets[-11:] = R + [13] * 3 + R
    ids = []
    for j in range(b):
        u = j * span
        e = u + k - 1
        z = e + k - 1
        offsets[u : u + 4] = U0
        offsets[e : e + 4] = E0
        if j == 0:
            offsets[e - 4 : e] = L0
        if j == b - 1:
            offsets[e + 4 : e + 8] = L1
        else:
            offsets[e + 4 : e + span] = [21, 0, 0, 15] + [15, 0, 0, 15] * (
                span // 4 - 2
            )
        offsets[z : z + 4] = G0
        d[Q[u]] = d[Q[u + 1]] = 2
        implicit.update([u, u + 1, e, e + 1, z + 2])
        ids.append(
            [
                Q[z + 2],
                U[cols[e - 1]][1],
                U[cols[e + 3]][1],
                Q[e],
                Q[e + 1],
                U[top[e - 1]][1],
                U[top[e + 3]][1],
                Q[u],
                Q[u + 1],
            ]
        )
    for j, x in enumerate(cols):
        a = offsets[j]
        d[U[cols[j - 1]][1]] = a // 9
        d[U[top[j - 1]][1]] = a // 3 % 3
        d[U[x][0]] = a % 3
    assert len(set(cols)) == L and sum(d.values()) % 3 == 0
    assert all(U[(x - k) % n][0] == Q[j - k] for j, x in enumerate(cols))
    return n, k, U, Q, d, implicit, ids


def example(b, span, seed):
    n, k, _U, Q, d, I, ids = design(b, span)
    C, K = fixture(n, k, d, Q[4], Q[6], seed)

    def keys(e):
        return [K[9 * e + 1 + 3 * ((a + 2 * (e % 2)) % 3)] for a in range(3)]

    return (
        C,
        [keys(e)[0] for j, e in enumerate(Q) if j not in I],
        [[keys(e) for e in row] for row in ids],
    )


def decode(Z, W):
    ans = []
    for row in Z:
        (t,) = [j for j, l in enumerate(row) if W[abs(l)] == int(l > 0)]
        ans.append(t)
    return ans


def check(C, H, I, W):
    D, X = joint_check(C, H, W)
    x = decode(I[0], W)[1]
    rlist = []
    for Z in I:
        w = decode(Z, W)
        r = w[3]
        assert x in (1, 2) and r in (1, 2)
        assert w == [-r % 3, x, x - 1, r, r, -x % 3, (1 - x) % 3, (r + 1) % 3, r]
        rlist.append(r)
    return x, rlist, D, X


def tiny():
    last = []
    for seed in (37, 38):
        C, H, I = example(1, 12, seed)
        A = I[0]
        assert len(C) == 7020 and len(H) == 34
        print("positions", seed, A[:5])
        # Same 34 pins throughout. First get a word without specifying either bit.
        W = read(C, H, L := [])
        x, rs, _, _ = check(C, H, I, W)
        assert L[-1][-1] == 5
        assert prior(C, H) is None and separate(C, H) is None
        print("unconditioned", seed, x, rs, L)
        for r in (1, 2):
            J = H + [A[0][-r % 3]]
            W = old(C, J, cap=4)
            x, rs, _, _ = check(C, J, I, W)
            assert rs == [r]
            print("prior cap four", seed, r, x)
        for x, r in product(range(3), repeat=2):
            J = H + [A[1][x], A[0][-r % 3]]
            W = read(C, J, L := [])
            if x == 0 or r == 0:
                assert W is False
            else:
                i, R, F, X = check(C, J, I, W)
                assert (i, R) == (x, [r])
                if x == r == 1:
                    K = Selector(X, F, seed - 37)
                    h = 2 * len(X)
                    assert K.variables[h : h + 2] == bytes((38 - seed, seed - 37))
                    probe(Field(K.Q), K)
                    last.append(K.variables[h + 1])
                for bad in (A[2][x % 3], A[3][3 - r]):
                    assert read(C, J + [bad]) is False
            print("cross", seed, x, r, J[-2:], bool(W), L, flush=True)
    return last


def chain():
    for b in (2, 4):
        for seed in (37, 38):
            C, H, I = example(b, 24, seed)
            for x in (1, 2):
                J = H + [I[0][1][x]]
                W = read(C, J, L := [])
                i, rs, _, _ = check(C, J, I, W)
                assert i == x and L[-1][-2:] == (5 * b, 5)
                if x == 1:
                    assert old(C, H, cap=8) is None
                    assert prior(C, H) is None
                print("chain", len(C), seed, b, len(H), L, x, rs, I[-1][2], flush=True)
                if x == 2:
                    assert read(C, J + [I[-1][2][0]]) is False
                want = [1 + (x + j) % 2 for j in range(b)]
                J += [row[0][-r % 3] for row, r in zip(I, want)]
                i, rs, _, _ = check(C, J, I, read(C, J))
                assert i == x and rs == want
                print("vertical list", seed, J[-b:], x, rs, flush=True)


def local():
    # Enumerate the raw exits before requiring the last group.
    out = []
    for x, r in product((1, 2), repeat=2):
        z = []
        for a, b in product(range(3), repeat=2):
            live = {(x, -x % 3)}
            for c, p, q in zip(E0, (0, r, r - 1, 0), (a, b, 0, 0)):
                T = step(c // 9, c // 3 % 3, c % 3, p, q)
                live = {t for s in live for t, _ in T[s]}
            z.extend((a, b, X) for X, Y in sorted(live) if (X + Y) % 3 == 0)
        assert len(z) > 1 and [(a, b, X) for a, b, X in z if a == b and a] != []
        assert [(a, b, X) for a, b, X in z if a == b and a] == [(r, r, x - 1)]
        out.append(z)
    print("raw exits", out)


def variant():
    rng = Random(1848)
    for b in (1, 2, 5, 10):
        n, k, U, Q, d, I, ids = design(b, 12 if b == 1 else 24)
        g, h = Q[4], Q[6]
        A = {e: 0 for j, e in enumerate(Q) if j not in I}
        count = 0
        for r in product((1, 2), repeat=b):
            if b > 5 and rng.randrange(64):
                continue
            for x in (1, 2):
                J = A | {row[0]: -v % 3 for v, row in zip(r, ids)} | {ids[0][1]: x}
                W = solve(U, k, d, g, h, 0, J, [])
                assert W and all(
                    [W[e] for e in row]
                    == [-v % 3, x, x - 1, v, v, -x % 3, (1 - x) % 3, (v + 1) % 3, v]
                    for row, v in zip(ids, r)
                )
                count += 1
        print("direct codes", n, count, flush=True)
    # Reuse the original capped solver on both feasible and impossible
    # one-strip cases with perturbed offsets and no long requests.
    n, k, U, Q, d, I, ids = design(1, 12)
    g, h = Q[4], Q[6]
    counts = [0, 0, 0]
    for j in range(100):
        A = {e: 0 for i, e in enumerate(Q) if i not in I}
        if j % 4 == 0:
            A[Q[26]] = j % 3
        E = d.copy()
        z = rng.randrange(2 * n)
        w = rng.randrange(2 * n)
        E[z] = (E[z] + 1) % 3
        E[w] = (E[w] + 2) % 3
        W = solve(U, k, E, g, h, 0, A, [])
        B = exhaustive(U, k, E, g, h, 0, A, [], 5)
        assert B is not None
        if W is None:
            counts[2] += 1
        else:
            assert bool(W) == bool(B)
            counts[int(bool(B))] += 1
    print("cap comparison", counts, flush=True)


if __name__ == "__main__":
    local()
    last = tiny()
    chain()
    variant()
    controls()
    calls(packet(), last)
