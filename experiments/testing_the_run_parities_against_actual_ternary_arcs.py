"""Independent local enumeration and the printed failure of single impulses."""

from itertools import permutations, combinations
from checking_translated_intervals_on_the_old_ternary_readings import (
    CASE,
    EIGHT,
    helical,
    printed_rows,
    transformed,
    neg,
    Random,
    trivial,
    kernels,
    follow,
)
from checking_the_printed_losses_after_matching_graphic_choices import score
from lifting_the_three_colour_trials_to_every_signed_row import force
from separating_ternary_arcs_by_the_parity_of_crossing_chords import (
    Chords,
    tour,
    read,
    f,
)
from extending_a_prescribed_ternary_colour_along_opposite_pairs import ALLOWED
import sweeping_the_first_chord_visits_for_a_prescribed_arc as prefix

TWELVE = [
    20,
    23,
    22,
    1,
    12,
    15,
    2,
    5,
    4,
    7,
    18,
    21,
    8,
    11,
    10,
    13,
    0,
    3,
    14,
    17,
    16,
    19,
    6,
    9,
]


def ports(A):
    return [(A[j], A[j + 1], j, j + 1) for j in range(0, len(A), 2)]


def words(P):
    X = {P[0][0]: 0}

    def rec(U):
        if not U:
            yield X.copy()
            return
        v = max(U, key=lambda i: sum(t in X for t in P[i]))
        x = P[v]
        free = [e for e in x if e not in X]
        for vals in ALLOWED:
            if all(X.get(j, r) == r for j, r in zip(x, vals)):
                X.update(zip(x, vals))
                yield from rec(U - {v})
                for j in free:
                    del X[j]

    yield from rec(set(range(len(P))))


def impulse(P):
    g = P[0][0]
    for _, _, _, good, X in prefix.rotations(P, g):
        for j in range(len(P)):
            if good >> j & 1:
                yield {i: f.value(f.L(j), r) for i, r in X.items()}


def compare(A):
    P = ports(A)
    H = Chords(*tour(P))

    def add(X):
        f.add(B, f.total(*(f.L(i, v - X[A[0]]) for i, v in X.items())))

    B = {}
    for X in impulse(P):
        add(X)
    ranks = [len(B)]
    single = []
    for r in [1, 2]:
        for S in H.patterns(r):
            X = H.support(S)
            if X:
                add(X)
                if r == 1:
                    single.append(X)
        ranks.append(len(B))
    T = list(words(P))
    for X in T:
        add(X)
    ranks.append(len(B))
    print("ranks", len(P), len(T), len(single), ranks, flush=True)
    if A is EIGHT:
        assert ranks == [7, 7, 8, 8]
        assert not any(X[0] == X[1] == X[12] != X[14] for X in (*impulse(P), *single))
    if A is TWELVE:
        assert ranks == [9, 9, 11, 12]
        assert not any(X[8] != X[20] for X in (*impulse(P), *single))
        assert [sum(X[8] == j for X in T) for j in range(3)] == [267, 108, 108]
    if A is CASE:
        assert len(single) == 19
        assert sum(X[22] != X[23] for X in single) == 10
        assert sum(X[11] != X[10] for X in T) == 198
        assert [
            (i, j)
            for i, j in combinations(range(len(A)), 2)
            if not any(X[i] != X[j] for X in single)
        ] == [(10, 11)]
        assert sum(X[23] == 1 for X in T) == 92


def controls():
    for n, number in zip(range(5, 9), [2, 6, 46, 376]):
        count = 0
        for p in permutations(range(n)):
            A = [None] * (2 * n)
            for i, j in enumerate(p):
                A[2 * j], A[2 * j + 1] = 2 * i, 2 * ((i + 1) % n) + 1
            E = {frozenset((t // 2, a // 2)) for t, a in enumerate(A)}
            if len(E) != 2 * n or any(len(e) < 2 for e in E) or not trivial(A):
                continue
            count += 1
            P = ports(A)
            H = Chords(*tour(P))
            Xs = list(words(P))
            assert len({tuple(X[i] for X in Xs) for i in range(2 * n)}) == 2 * n
            if count == 1:
                seen = {
                    frozenset(j for j, v in X.items() if v != b)
                    for b in range(3)
                    for X in Xs
                }
                for m in range(1 << (2 * n)):
                    S = frozenset(j for j in range(2 * n) if m >> j & 1)
                    Y = H.support(S)
                    assert (Y is not None) == (S in seen)
                    if Y:
                        assert all(tuple(Y[i] for i in R) in ALLOWED for R in P)
                print("supports", n, len(seen), flush=True)
        assert count == number
        print("standardized graphs", n, count, flush=True)


def fixed_grid():
    for d in range(4, 30):
        A = helical(d)
        n = d * d
        p = [(i + d) % n for i in range(n)]
        W = sum(([i, p[i]] for i in range(n)), [])
        E = sum(([2 * i, 2 * ((i + 1) % n) + 1] for i in range(n)), [])
        H = Chords(W, E)
        i = E.index(A[0] ^ 1)
        S = {E[(i + j) % (2 * n)] for j in [*range(-2 * d - 3, -2), 0, 1]}
        Y = H.support(S)
        assert Y and Y[A[0]] == 0 and Y[A[0] ^ 1] != 0
        assert sum(sum(bool(Y[t]) for t in R) >= 3 for R in ports(A)) == 4
        if d < 12:
            U = [H.support(S) for S in H.patterns(1)]
            assert len({tuple(X[i] for X in U) for i in range(2 * n)}) == 2 * n
    print("two runs at four junctions", d, flush=True)


def signed():
    A = TWELVE
    assert trivial(A)
    for s in [37, 38]:
        C, K = transformed(printed_rows(3 * len(A), neg(A)), Random(s))
        key = K[76]
        assert follow(C, key) is None and prefix.read(C, key) is None
        assert kernels(C, key, [], cap=1)
        W = read(C, key, L := [], 2)
        assert W and L[-1][0] == 2
        Y = W | {len(W) + 1: 0, len(W) + 2: 0}
        assert score(force(C, key), Y) == 0 and score(force(C, K[73]), Y) == 1
        print(len(C), s, key, L, flush=True)


if __name__ == "__main__":
    for A in (EIGHT, TWELVE, CASE):
        compare(A)
    signed()
    fixed_grid()
    controls()
