"""Verify the diamond on all named pairs, then compare the public algorithms."""

from itertools import combinations, product

from choosing_a_signed_arc_with_one_condition_on_six_terminals import (
    ALLOWED,
    boundary,
    diamonds,
    f,
    positive_search,
    read,
    table,
)
from choosing_a_square_line_by_successive_ternary_probes import Trial, close, dimensions
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import read as cactus
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read as junction
from reading_a_prescribed_arc_with_one_affine_four_terminal_piece import read as affine
from separating_two_arcs_by_a_centred_ternary_change import (
    FOUR,
    HIT,
    MISS,
    SMALL,
    Random,
    cover,
    host,
    neg,
    printed_rows,
    transformed,
    trivial,
)


def actual(A):
    n = len(A) // 2
    E = set()
    C = [f.L(A[0] + 1)]
    L = []
    for i in range(n):
        x, y, z, t = [f.L(j + 1) for j in [A[2 * i], A[2 * i + 1], 2 * i, 2 * i + 1]]
        C.append(f.total(x, y, z[::-1], t[::-1]))
        L.append([f.plus(x, y[::-1]), f.plus(z, t[::-1])])
    rank = lambda s: sum(
        sum(bool(s[j]) for j in [A[2 * i], A[2 * i + 1], 2 * i, 2 * i + 1]) >= 3
        for i in range(n)
    )
    for mode in product(range(2), repeat=n):
        B = {}
        for c in C + [l[b] for b, l in zip(mode, L)]:
            f.add(B, c)
        free = [i + 1 for i in range(2 * n) if i + 1 not in B]
        for vals in product(range(3), repeat=len(free)):
            s = f.solution(
                list(B.values())
                + [f.plus(f.L(i), f.L(0, -x)) for i, x in zip(free, vals)]
            )
            x = tuple(f.value(f.L(i + 1), s) for i in range(2 * n))
            E.add(x)
    return sorted(E, key=rank), rank


def pairs(A):
    P = [(A[i], A[i + 1], i, i + 1) for i in range(0, len(A), 2)]
    assert trivial(A)
    S, inside, rim = next(diamonds(P, {e: i // 2 for i, e in enumerate(A)}))
    assert set(rim) == set(boundary(P, S)[0])
    T = table(P, S, rim)
    assert len(T) == 41
    assert sum(not sum(k[:3]) % 3 for k in T) == 27
    count = 0
    for e, g in combinations(range(len(A)), 2):
        L = []
        X = positive_search(P, e, g, 1, L, 0)
        assert X and X[e] == 1 and X[g] == 0
        assert all(tuple(X[j] for j in R) in ALLOWED for R in P)
        count += 1
    print("pairs", len(P), count, sorted(S), inside, flush=True)


def compare(A, e):
    assert trivial(A)
    Z, cost = actual(A)
    D = [z for z in Z if z[e] == 1]
    print("solutions", len(Z), len(D), min(map(cost, D), default=None), flush=True)
    T = neg(A)
    for seed in (37, 38):
        C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
        literal = K[9 * e + 3 * ((2 * (e % 2) + 1) % 3) + 1]
        L = []
        W = read(C, literal, L)
        assert bool(W) == bool(D) and W is not None
        assert not affine(C, literal)
        assert junction(C, literal) is None
        old = cactus(C, literal)
        if D:
            assert old is None
        else:
            assert old is False
        H = Trial(C, literal)
        root = []
        for d in (2, 3):
            P = close(H.H, [], d)
            root.append(dimensions(P, H.H.shape[1] - 1, d) if P else None)
            log = []
            word = H.search(d, log)
            assert bool(word) == (d == 3 and bool(D))
        if A == MISS:
            assert root[-1] == (37, 26)
            assert close(H.H, [], 4) is None
        print("control", len(C), seed, literal, L, root, flush=True)


def larger():
    for k in (2, 3, 4):
        A = cover(HIT, [4, 6, 8], k)
        assert trivial(A)
        T = neg(A)
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            assert cactus(C, K[22])
            assert junction(C, K[22]) is None
        print("prior", len(C), flush=True)
    for r in (4, 5, 7, 9, 16, 23):
        A = host(r)
        assert trivial(A)
        T = neg(A)
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            L = []
            assert read(C, K[22], L, 4)
            assert L[0][0] == "diamond"
            assert read(C, K[9 * A[0] + 4], [], 4) is False
            assert read(C, K[9 * A[0] + 1], [], 4)
            assert junction(C, K[22])
            print("torus", r, len(C), seed, K[22], L, flush=True)


if __name__ == "__main__":
    pairs(FOUR)
    pairs(host(4))
    for A, e in ((SMALL, 0), (MISS, 11), (HIT, 2), (FOUR, 4)):
        compare(A, e)
    larger()
