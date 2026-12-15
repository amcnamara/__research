"""Change a single four-column separator, retaining every possible return sum."""

from collections import Counter
from itertools import product

from closing_a_changed_boundary_between_two_ternary_pairs import read as changed
from joining_ternary_strips_across_unpinned_links import read as ordered_read
from reading_separate_ternary_choices_across_multiple_strips import read as earlier_read
from transmitting_many_requested_ternary_options_between_strips import (
    COPY,
    FIX,
    ZERO,
    Field,
    Selector,
    calls,
    column,
    controls,
    fixture,
    force,
    instance,
    joint_check,
    literal,
    mul,
    packet,
    pairs,
    probe,
    score,
)

CUT = ((0, 1, 0), (2, 0, 0), (1, 1, 1), (1, 1, 1))


def vary(b, m, seed, cut=CUT, i=0):
    n, k, U, d, Q, J = instance(b, m)
    g, h = Q[0][:2]
    for t, (u, v, w) in enumerate(cut):
        j = (2 * (k - 1) - 1 + (k + 1) * (7 * i + 3 + t)) % n
        d[U[j - k - 1][1]] = u
        d[U[j - 1][1]] = v
        d[U[j][0]] = w
    C, K = fixture(n, k, d, g, h, seed)
    H = [literal(K, e, 0) for e in J]
    A, B = ([literal(K, Q[1][p], t) for t in range(3)] for p in (7 * i, 7 * i + 7))
    return C, H, A, B


H = (1, 1)
I = {(x, x) for x in pairs}
mid = [x for x in pairs if sum(x) % 3 == 2]


def open3(x, y):
    T = I
    for j, row in enumerate(COPY):
        T = mul(T, column(*row, (0, *x)[j], (*y, 0)[j]))
    return T


R = {(x, y) for x in pairs for y in pairs if (H, H) in open3(x, y)}
L = {(a, b): {v for u, v in open3(a, b) if u == H} for b, a in R}
T = {(a, b): {u for u, v in open3(a, b) if v == H} for b, a in R}


def tables(L, T, M):
    return {
        (a, b, c, d)
        for (a, b), z in L.items()
        for (c, d), w in T.items()
        if any((x, y) in M for x in z for y in w)
    }


def cable(cut):
    M = I
    for row in cut:
        M = mul(M, column(*row, 0, 0))
    return {(x, y) for x, y in M if x in mid and y in mid}


def summarized():
    # Retain all possible horizontal pairs of sum two. A separator with zero
    # total shift maps each of these to a subset of the same three states.
    booked = Counter({(frozenset((i, i) for i in mid), 0): 1})
    for _ in range(4):
        nxt = Counter()
        for (rel, s), count in booked.items():
            for row in product(range(3), repeat=3):
                nxt[frozenset(mul(rel, column(*row, 0, 0))), (s + sum(row)) % 3] += (
                    count
                )
        booked = nxt
    assert sum(booked.values()) == 27**4
    return {M: n for (M, t), n in booked.items() if not t}


def projected(M, first):
    W = tables(L, T, M)
    return {(a[0], c[0]) for a, b, c, d in W if not first or a in ZERO}


def census():
    assert len(R) == 13 and mul(R, R) == R
    assert all(L[a, b] <= L[a, a] for a, b in L if L[a, b])
    assert all(a == b for a, b in T if T[a, b])
    seen = summarized()
    assert sum(seen.values()) == 177147
    for first in (True, False):
        hist = Counter()
        missing = 0
        for M, n in seen.items():
            U = projected(M, first)
            Y = [{b for a, b in U if a == t} for t in range(3)]
            assert Y[1] <= Y[0] <= Y[2] and (first or Y[0] == Y[2])
            if all(Y) and len(set().union(*Y)) == 3:
                hist[len(U)] += n
                missing += n * (len(U) < 9)
        assert (
            hist[9] == 27002 and missing == 2434 and hist[8] == (622 if first else 926)
        )
        print("balanced", first, len(seen), sorted(hist.items()), missing)
    M = cable(CUT)
    D = tables(L, T, M)
    assert len(M) == 5 and all(
        projected(M, w) == set(pairs) - {(1, 2)} for w in (True, False)
    )
    assert len(D) == 52 and len({(a, c) for a, b, c, d in D}) == 45
    assert {(a, b) for a, b, c, d in D if a != b} == {((2, 2), (1, 0))}
    E = [(a, b, c, d) for a, b, c, d in D if a in ZERO]
    assert len(E) == 17 and all(a == b and c == d for a, b, c, d in E)
    print("all totals and restricted", len(D), len(E), sorted(M), flush=True)


def constrained(C, J, W):
    # Batch the disjoint four-clause additions, checking the same fresh indices.
    start = len(W) + 1
    D = tuple(C) + tuple(
        (e, a * (start + 2 * j), b * (start + 2 * j + 1))
        for j, e in enumerate(J)
        for a, b in product((-1, 1), repeat=2)
    )
    X = W | {i: 0 for i in range(start, start + 2 * len(J))}
    assert not score(D, X)
    if len(C) < 10000:
        assert (D, X) == joint_check(C, J, W)
    return D, X


def public(b, m, i, seed, markers):
    C, H, A, B = vary(b, m, seed, i=i)
    old, F, X, Y = vary(b, m, seed, FIX, i)
    assert H == F and A == X and B == Y
    small = b == 2
    survived = []
    for x, y in pairs if b < 4 else ((1, 2), (1, 0), (0, 2)):
        J = H + [A[x], B[y]]
        log = []
        W = changed(C, J, log)
        if small:
            assert earlier_read(C, J, cap=6) is None
            prior = ordered_read(C, J, cap=4)
            assert prior is not None and bool(prior) == ((x, y) != (1, 2))
        if (x, y) == (1, 2):
            assert W is False
            assert earlier_read(C, J) is None
            if not small:
                assert ordered_read(C, J, cap=4) is None
                assert log == [("excluded", 4, 45, 17)] * 3
            V = earlier_read(old, J)
            assert V and not score(old, V)
            constrained(old, J, V)
            print("changed", b, m, seed, len(C), len(H), J[-2:], log, flush=True)
            continue
        assert W
        survived.append((x, y))
        D, V = constrained(C, J, W)
        if (x, y) == (1, 0):
            assert score(force(D[:-4], B[2]), V) == 1
            if small:
                Z = Selector(V, D, seed - 37)
                j = 2 * len(V)
                assert Z.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                probe(Field(Z.Q), Z)
                markers.append(Z.variables[j + 1])
    print("live", b, m, seed, len(survived), A, B, flush=True)


if __name__ == "__main__":
    census()
    marks = []
    for b, m, i in ((2, 3, 0), (3, 11, 1), (4, 29, 1)):
        for seed in (37, 38):
            public(b, m, i, seed, marks)
    controls()
    calls(packet(), marks)
