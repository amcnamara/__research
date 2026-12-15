"""Charge both original clocks and check literal scores on signed requests."""

from itertools import permutations, product

from checking_a_growing_opposite_pair_cycle_against_two_line_changes import (
    Random,
    f,
    hard,
    printed_rows,
    read,
    transformed,
    wide,
)
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from extending_a_prescribed_ternary_colour_along_opposite_pairs import deviation
from lifting_the_three_colour_trials_to_every_signed_row import force


def live():
    last = []
    for name, T, i in (("hard", hard(1), 118), ("wide", wide(9), 166)):
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            literal = K[i]
            L = []
            W = read(C, literal, L)
            assert W
            X = W | {len(W) + 1: 0, len(W) + 2: 0}
            D = force(C, literal)
            assert score(D, X) == 0 and score(force(C, K[i + 3]), X) == 1
            print(name, len(C), seed, literal, L, flush=True)
            if name == "hard":
                S = Selector(X, D, seed - 37)
                j = 2 * len(X)
                assert S.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[j + 1])
    return last


def compare(A, S):
    # All pairings of equal-sized signed terminal sets, including loops,
    # parallel edges and disconnected networks. Register one fixed frame.
    n = len(A) // 2
    E = []
    D = []

    def emit(u, v, p):
        e = len(E)
        E.append((u, v, {(a, b): 3 * e + a for a, b in enumerate(p)}))
        return e

    for e in range(2 * n):
        i = A.index(e)
        emit(e, i, [(i % 2 + S[i] * (u - 2 * (e % 2))) % 3 for u in range(3)])
    for j in range(n):
        inside = tuple(
            emit(2 * j + a, 2 * j + b, [(x + int(a == b == 0)) % 3 for x in range(3)])
            for a, b in product(range(2), repeat=2)
        )
        D.append((inside, (A[2 * j], A[2 * j + 1], 2 * j, 2 * j + 1), ((0, 1, 2),) * 4))
    R = list(f.port_rows(E, D))
    C, L = f.equations(R)
    base = f.solution(C + L)
    B = [[f.value(x, base) for x in row] for row in R]
    costs = {}
    for vals in product(range(3), repeat=2 * n):
        X = f.total(f.L(0), *(f.L(e + 1, v) for e, v in enumerate(vals)))
        states = [tuple(f.value(x, X) for x in row) for row in R]
        if any(t not in f.STATES for t in states):
            continue
        k = sum(
            sum(a != b for a, b in zip(before, after)) >= 3
            for before, after in zip(B, states)
        )
        for r in f.lift(E, D, R, X):
            costs[r] = min(costs.get(r, n + 1), k)
    for r in range(18 * n):
        log = []
        J = deviation(E, D, r, log, n)
        if not J:
            assert r not in costs
        else:
            assert r in J and (0 if log[-1][0] == "center" else log[-1][1]) == costs[r]
    return len(costs)


def tiny():
    for n in (1, 2):
        count = 0
        possible = 0
        for A in permutations(range(2 * n)):
            for S in product((1, -1), repeat=2 * n):
                possible += compare(A, S)
                count += 1
        print(n, count, possible, 18 * n * count, flush=True)


if __name__ == "__main__":
    tiny()
    controls()
    calls(packet(), live())
