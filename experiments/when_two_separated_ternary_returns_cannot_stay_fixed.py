"""Check whether the one-row diagonal shortcut survives a second changed row."""

from itertools import product

from checking_a_forced_third_colour_on_disjoint_short_links import (
    both,
    ordinary,
    physical64,
    rank_two,
)
from checking_two_ternary_pairs_with_just_the_middle_columns_changed import (
    CUT,
    H,
    I,
    R,
    changed,
    column,
    earlier_read,
    fixture,
    instance,
    literal,
    mul,
    open3,
    ordered_read,
    pairs,
    score,
    vary,
)
from transmitting_many_requested_ternary_options_between_strips import (
    ZERO,
    force,
    read,
    sample,
)


def verify(C, J, W):
    assert W and not score(C, W)
    X = W | {len(W) + i: 0 for i in range(1, 2 * len(J) + 1)}
    for t in J:
        C = force(C, t)
    assert not score(C, X)


def controls(seed):
    P, D, q, g, h, E, _ = ordinary(12, 4)
    C, Q = physical64(P, D, q, g, h, seed)
    rank_two(E)
    for k in range(3):
        J = [Q[0][2], Q[1][1], Q[2][k]]
        W = both(C, J, [])
        if k == 1:
            verify(C, J, W)
        else:
            assert W is False
    print("three readings", seed, J[:2], "force", Q[2][1])
    C, H, T = sample(2, 3, seed)
    J = list(H) + [T[1][0][1], T[1][7][2]]
    verify(C, J, read(C, J))
    D, K, L, M = vary(2, 3, seed)
    assert J == K + [L[1], M[2]]
    assert earlier_read(D, J, cap=6) is None and changed(D, J) is False
    print("one change", seed, J[-2:])


def relations():
    # Carry all nine horizontal states in the intervening four columns.
    middle = I
    for row in CUT:
        middle = mul(middle, column(*row, 0, 0))
    left = {
        (a, b): {v for u, v in open3(a, b) if u == H}
        for a, b in product(pairs, repeat=2)
    }
    right = {
        (a, b): {u for u, v in open3(a, b) if v == H}
        for a, b in product(pairs, repeat=2)
    }
    Y = {
        ((a, c), (b, d))
        for (a, b), s in left.items()
        for (c, d), t in right.items()
        if any((x, y) in middle for x in s for y in t)
    }
    V = {((a, c), (b, d)) for a, b in R for c, d in R}
    assert (len(Y), len(V)) == (394, 169)
    one = {(u, v) for u, v in Y if u[0] in ZERO and (v, u) in V}
    assert len(one) == 17 and all(u == v for u, v in one)
    a = ((0, 0), (1, 1))
    possible = [
        (a, b, c, d)
        for x, b in V
        if x == a
        for y, c in Y
        if y == b
        for z, d in V
        if z == c and (d, a) in Y
    ]
    b = ((0, 0), (0, 2))
    c = ((0, 2), (2, 1))
    assert possible == [(a, b, c, c)]
    return possible[0]


def trials(seed, trace):
    n, k, U, d, Q, J = instance(5, 4)
    for r in (0, 2):
        for t, (x, y, z) in enumerate(CUT):
            j = ((k - 1) * r - 1 + (k + 1) * (3 + t)) % n
            d[U[j - k - 1][1]], d[U[j - 1][1]], d[U[j][0]] = x, y, z
    J.update({a: 0 for q in Q for a in q[14:]})
    J.update({Q[0][p]: int(p > 1) for p in (0, 1, 7, 8)})
    C, K = fixture(n, k, d, *Q[0][:2], seed)
    F = [literal(K, e, t) for e, t in J.items()]
    assert len(C) == 25200 and len(F) == 128
    choices = [literal(K, Q[1][7], t) for t in range(3)]
    for p, v in enumerate(choices):
        W = ordered_read(C, F + [v], cap=4)
        if p:
            assert W is False
            continue
        verify(C, F + [v], W)
        for q, row in zip(Q, trace, strict=True):
            for j, values in enumerate(row):
                for i, t in enumerate(values):
                    name = literal(K, q[7 * j + i], t)
                    assert W[abs(name)] == int(name > 0)
    print("two changes", seed, F[-4:], "force", choices[0], "exclude", choices[1:])


if __name__ == "__main__":
    trace = relations()
    print("only ordered trace", trace)
    for seed in (37, 38):
        controls(seed)
        trials(seed, trace)
