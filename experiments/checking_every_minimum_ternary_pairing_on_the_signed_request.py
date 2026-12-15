"""Direct switching and full-word comparisons, then original signed clauses."""

from collections import Counter
from itertools import combinations
from random import Random

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from checking_the_ternary_span_and_two_link_transport import graph, ports
from checking_translated_intervals_on_the_old_ternary_readings import EIGHT
from choosing_a_square_line_by_successive_ternary_probes import Trial
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import read as cactus
from lifting_the_three_colour_trials_to_every_signed_row import force
from looking_for_a_visible_kernel_in_one_ternary_basis import read as kernels
from pairing_the_four_reversed_tails_on_actual_ternary_words import (
    f,
    frames,
    partitions,
    read,
    solve,
    tests,
)
from reading_three_unavoidable_reversals_on_a_ternary_chart import ALLOWED, three
from separating_two_arcs_by_a_centred_ternary_change import (
    MISS,
    printed_rows,
    transformed,
    trivial,
)

CORE = [10, 17, 16, 9, 5, 15, 14, 4, 11, 0, 12, 8, 1, 13, 2, 6, 3, 7]
NEG = (5, 6, 10, 13)
BASE = [14, 21, 20, 11, 9, 19, 18, 4, 8, 5, 13, 0, 16, 10, 12, 15, 1, 17, 2, 6, 3, 7]
N0 = (5, 6, 12, 17)


def parcel(d):
    if d == 0:
        return graph(5, 2)
    return [
        t
        for i in range(d * d)
        for t in (2 * (i // d * d + (i - 1) % d), 2 * ((i - d) % (d * d)) + 1)
    ]


def attach(A, j, H):
    R = A.copy()
    n = len(R)
    R[R.index(j)] = n
    return R + [j if x == 0 else x + n for x in H]


def build(d):
    B = CORE[:]
    for j in (5, 13, 3, 6, 8):
        B = attach(B, j, parcel(d if j == 13 else 0))
    edges = {frozenset((j // 2, k // 2)) for j, k in enumerate(B)}
    assert len(edges) == len(B) and all(len(e) == 2 for e in edges)
    return B


def words(B, N):
    P = ports(B)

    def rec(Q, X):
        if not Q:
            yield X
            return
        R = max(Q, key=lambda R: len(set(R) & X.keys()))
        for state in ALLOWED:
            A = X.copy()
            for i, (j, value) in enumerate(zip(R, state)):
                z = (-value if j in N and i < 2 else value) % 3
                if A.setdefault(j, z) != z:
                    break
            else:
                yield from rec(Q - {R}, A)

    yield from rec(set(P), {})


def switching_orbit(B, N):
    for s in range(1 << (len(B) // 2)):
        cut = {j for i, j in enumerate(B) if ((s >> (i // 2)) ^ (s >> (j // 2))) & 1}
        yield tuple(sorted(set(N) ^ cut))


def direct(B, N):
    sets = {R for R in switching_orbit(B, N) if len(R) <= 4}
    assert sets and all(len(R) == 4 for R in sets)
    bit, U, count = tests(ports(B), set(N))
    assert count == len(sets)
    rows = sorted(sets)
    masks = [sum(bit[j] for j in R) for R in rows]
    assert all(t in masks for t in U)
    A = list(words(B, N))
    for e in range(len(B)):
        L = [X for X in A if X[e] == 1]
        forced = all(all(sum(bool(X[j]) for j in R) == 3 for R in rows) for X in L)
        for contract in [False, True]:
            Y = solve(ports(B), N, e, 1, Q := [], contract=contract)
            if not L:
                assert Y is False
            else:
                assert Y in L and Q[-1] == ("forced", forced)
                assert forced == all(sum(bool(Y[j]) for j in R) == 3 for R in rows)
    return A, rows


def compare():
    assert trivial(EIGHT)
    for j in sorted(set(EIGHT) - {4, 6, 8}):
        A, N = direct(EIGHT, (4, 6, 8, j))
        L = [X for X in A if X[6] == 1]
        assert L and all(any(sum(bool(X[q]) for q in R) != 3 for R in N) for X in L)
        if j == 0:
            assert len(L) == 9 and all(
                any(sum(bool(X[q]) for q in R) == 3 for R in N) for X in L
            )
        print("fourth", j, len(N), len(L))
    for B, S, e in [(MISS, (0, 2, 4, 12), 0), (CORE, NEG, 14), (BASE, N0, 18)]:
        A, N = direct(B, S)
        L = [X for X in A if X[e] == 1]
        counts = [sum(sum(bool(X[q]) for q in R) != 3 for X in L) for R in N]
        occ = Counter(tuple(X[j] for j in S) for X in L)
        if B == MISS:
            assert len(A) == 39 and len(L) == 11 and counts == [0, 8, 5, 7, 9, 8, 9]
        else:
            assert (
                len(A) == 133
                and len(L) == 8
                and counts == [0] * (1 if B == CORE else 4)
            )
            assert occ == {(a, a, z, a - z): 2 for a in (1, 2) for z in (0, a)}
        print(
            "minimum",
            len(B) // 2,
            len(A),
            len(L),
            N,
            counts,
            sorted(occ.items()),
            flush=True,
        )
    assert tests(ports(EIGHT), {4, 6, 8}) is None
    assert solve(ports(CORE), NEG, 14, 1, [], cap=0) is None
    # At full test rank every support pairs, tested at every active edge.
    for B in [EIGHT, MISS]:
        classes = set()
        for Q in combinations(range(len(B)), 4):
            data = tests(ports(B), set(Q))
            if data is None or len(data[1]) != len(B) // 2:
                continue
            classes.add(min(R for R in switching_orbit(B, Q) if len(R) == 4))
        assert len(classes) == 24
        for Q in sorted(classes):
            bit, U, _ = tests(ports(B), set(Q))
            for X in words(B, Q):
                active = sum(bit[j] for j in X if X[j])
                assert any((u & active).bit_count() % 2 == 0 for u in U)
        print("full", B == EIGHT, len(classes), flush=True)


def instances():
    for j in sorted(set(EIGHT) - {4, 6, 8}):
        yield EIGHT, (4, 6, 8, j), 6, False
    yield MISS, (0, 2, 4, 12), 0, False
    yield CORE, NEG, 14, True
    yield BASE, N0, 18, True
    for d in (0, 4, 7, 12, 21):
        yield build(d), NEG, 14, True


def live():
    last = []
    for B, N, e, forced in instances():
        T = three(B, N)
        if len(B) > 22:
            assert tests(ports(B), set(N))[2] == 8
        for seed in (37, 38):
            C, K = transformed(printed_rows(3 * len(B), T), Random(seed))
            req = 9 * e + 4
            key = K[req]
            W = read(C, key, L := [])
            assert W and L[-1] == ("forced", forced)
            X = W | {len(W) + 1: 0, len(W) + 2: 0}
            D = force(C, key)
            assert score(D, X) == 0 and score(force(C, K[req - 3]), X) == 1
            if len(B) <= 22:
                assert kernels(C, key, []) and cactus(C, key)
                if B != EIGHT:
                    assert Trial(C, key).search(3, [])
            elif len(B) <= 156:
                assert kernels(C, key, []) and cactus(C, key)
            if len(B) > 22 or B == CORE:
                M = f.RainbowSource(C)
                sides, E = f.identify(M.triples, parallel=True)
                assert [frames(E, z)[0] for z in partitions(sides, E)] == [1]
                assert L[1][2:] == (9, 1, 1) and L[2][1::2] == (4, 5)
            if len(B) == 156:
                assert read(C, key, [], cap=6, contract=False) is None
            if B == CORE:
                S = Selector(X, D, seed - 37)
                i = 2 * len(X)
                assert S.variables[i : i + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[i + 1])
            print("signed", len(C), seed, key, L, flush=True)
    return last


if __name__ == "__main__":
    compare()
    last = live()
    controls()
    calls(packet(), last)
